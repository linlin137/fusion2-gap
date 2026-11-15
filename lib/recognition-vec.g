# Douglas--Reutter criterion and Postnikov data for 2-group-graded 2Vect.

FG2VecSection := function(c, quotient, projection, candidates, fibers, elements)
    local position, projected, products, multiply, one, neutral, seed, unit,
          generators, propagate, search;
    position := g -> Position(elements, g);
    projected := List(c.simples, s -> Image(projection, s.grade));
    products := [];
    for seed in candidates do
        products[seed] := [];
    od;
    multiply := function(i, j)
        local terms;
        if not IsBound(products[i][j]) then
            terms := Fusion2Product(c, i, j);
            if Length(terms) <> 1 or terms[1].multiplicity <> 1
                or not terms[1].id in candidates then
                Error("rank-one objects failed to form the invertible object group");
            fi;
            products[i][j] := terms[1].id;
        fi;
        return products[i][j];
    end;

    one := One(quotient);
    neutral := fibers[position(one)];
    seed := neutral[1];
    unit := First(neutral, i -> multiply(seed, i) = seed);
    generators := Filtered(GeneratorsOfGroup(quotient), q -> q <> one);

    # Growing the section on the Cayley graph enforces all relations between
    # the currently chosen generator images, even before all are assigned.
    propagate := function(images)
        local assignment, queue, index, q, i, next, target, value;
        assignment := [];
        assignment[position(one)] := unit;
        queue := [one];
        index := 1;
        while index <= Length(queue) do
            q := queue[index];
            for i in [1..Length(images)] do
                next := q * generators[i];
                target := position(next);
                value := multiply(assignment[position(q)], images[i]);
                if projected[value] <> next then
                    Error("invertible product has an inconsistent grade");
                fi;
                if IsBound(assignment[target]) then
                    if assignment[target] <> value then
                        return fail;
                    fi;
                else
                    assignment[target] := value;
                    Add(queue, next);
                fi;
            od;
            index := index + 1;
        od;
        return assignment;
    end;
    search := function(images)
        local assignment, candidate, found;
        assignment := propagate(images);
        if assignment = fail or Length(images) = Length(generators) then
            return assignment;
        fi;
        for candidate in fibers[position(generators[Length(images)+1])] do
            found := search(Concatenation(images, [candidate]));
            if found <> fail then
                return found;
            fi;
        od;
        return fail;
    end;
    return search([]);
end;

FG2VecAct := function(grades, arrow)
    return List([1..Length(grades)], i ->
        arrow[i] * grades[i] / arrow[i+1]);
end;

# Lift each tuple to the slice defined by the chosen grade representatives.
# The crossing arrow from that slice has first coordinate one.
FG2VecCrossing := function(one, base, grades)
    local q, i;
    q := [one];
    for i in [1..Length(grades)] do
        Add(q, grades[i]^-1 * q[i] * base[i]);
    od;
    return q;
end;

FG2VecRetractArrow := function(source, arrow, target)
    return List([1..Length(arrow)], i ->
        target[i]^-1 * arrow[i] * source[i]);
end;

# Stabilizer loops in D_r = G^r // H^(r+1), in left coordinates.
FG2VecLoop := function(grades, a)
    local arrow, g;
    arrow := [a];
    for g in grades do
        Add(arrow, Last(arrow)^g);
    od;
    return arrow;
end;

FG2VecEdgeCochain := function(model, g, u, v)
    local c, simple, base, h, j, q0, q1, q2, r1, r2;
    c := model.context;
    simple := model.object(Image(model.projection, g));
    base := simple.grade;
    h := FG2VecAct([g], u)[1];
    j := FG2VecAct([h], v)[1];
    q0 := FG2VecCrossing(c.one, [base], [g]);
    q1 := FG2VecCrossing(c.one, [base], [h]);
    q2 := FG2VecCrossing(c.one, [base], [j]);
    r1 := FG2VecRetractArrow(q0, u, q1);
    r2 := FG2VecRetractArrow(q1, v, q2);

    # Transport from the stabilizer slice by the prism of its retraction.
    return FG2Mod1(
          FG2BarValue(simple.data, simple.cochain, [r1[1], r2[1]])
        + FG2Edge(c, base, q0, u, v)
        - FG2Edge(c, base, r1, q1, v)
        + FG2Edge(c, base, r1, r2, q2));
end;

FG2VecTriangle := function(c, grades, u, v)
    local next, last, g, f;
    if not c.twisted then
        return 0;
    fi;
    g := grades[1];
    f := grades[2];
    next := FG2VecAct(grades, u);
    last := FG2VecAct(next, v);
    return FG2Mod1(
          c.pi([f, g, u[1], v[1]])
        - c.pi([f, u[2], next[1], v[1]])
        + c.pi([f, u[2], v[2], last[1]])
        + c.pi([u[3], next[2], next[1], v[1]])
        - c.pi([u[3], next[2], v[2], last[1]])
        + c.pi([u[3], v[3], last[2], last[1]]));
end;

# Difference between the chosen edge cochain on the product and the
# convolution cochain on the two inputs. Here d_v mu = -delta_h b - P_2 pi.
FG2VecProductDifference := function(model, grades, u, v)
    local g, f;
    g := grades[1];
    f := grades[2];
    return FG2Mod1(
          FG2VecEdgeCochain(model, g*f, u{[1,3]}, v{[1,3]})
        - FG2VecEdgeCochain(model, g, u{[1,2]}, v{[1,2]})
        - FG2VecEdgeCochain(model, f, u{[2,3]}, v{[2,3]})
        - FG2VecTriangle(model.context, grades, u, v));
end;

FG2VecPairData := function(model, q, r)
    local base, values, data, i, j;
    i := Position(model.elements, q);
    j := Position(model.elements, r);
    if not IsBound(model.pairs[i][j]) then
        base := [model.object(q).grade, model.object(r).grade];
        data := model.bar;
        values := FG2Trivialize(data, 1, List(data.pairs, p ->
            FG2VecProductDifference(model, base,
                FG2VecLoop(base, p[1]), FG2VecLoop(base, p[2]))));
        if values = fail then
            Error("a chosen section did not admit its product equivalence");
        fi;
        model.pairs[i][j] := rec(base := base, values := values);
    fi;
    return model.pairs[i][j];
end;

FG2VecProductCochain := function(model, grades, u)
    local pair, q0, q1, r, next;
    pair := FG2VecPairData(model, Image(model.projection, grades[1]),
                                 Image(model.projection, grades[2]));
    next := FG2VecAct(grades, u);
    q0 := FG2VecCrossing(model.context.one, pair.base, grades);
    q1 := FG2VecCrossing(model.context.one, pair.base, next);
    r := FG2VecRetractArrow(q0, u, q1);
    return FG2Mod1(
          FG2BarValue(model.bar, pair.values, [r[1]])
        + FG2VecProductDifference(model, pair.base, q0, u)
        - FG2VecProductDifference(model, pair.base, r, q1));
end;

FG2VecTetrahedron := function(c, grades, loop)
    local g, h, j;
    g := grades[1];
    h := grades[2];
    j := grades[3];
    return FG2Mod1(c.pi([j, h, g, loop[1]])
                 - c.pi([j, h, loop[2], g])
                 + c.pi([j, loop[3], h, g])
                 - c.pi([loop[4], j, h, g]));
end;

# The associator character is delta_h mu + P_3 pi. The horizontal order
# runs from the right end to the left end of a string of grades. On four
# factors the horizontal differential agrees with the ordinary left-module
# coboundary, where q acts on a character chi by chi(a^lift(q)).
FG2VecPostnikovPhase := function(model, grades, a)
    local u, g, h, j;
    u := FG2VecLoop(grades, a);
    g := grades[1];
    h := grades[2];
    j := grades[3];
    return FG2Mod1(
          FG2VecProductCochain(model, [g,h], u{[1,2,3]})
        - FG2VecProductCochain(model, [g,h*j], u{[1,2,4]})
        + FG2VecProductCochain(model, [g*h,j], u{[1,3,4]})
        - FG2VecProductCochain(model, [h,j], u{[2,3,4]})
        + FG2VecTetrahedron(model.context, grades, u));
end;

InstallGlobalFunction(FG2RecognizeVec, function(c)
    local H, projection, quotient, elements, candidates, fibers, sections,
          dual, model, postnikov, action;
    H := c.subgroup;
    if not IsAbelian(H) then
        return rec(status := "no", reason := "Rep(H) has noninvertible simple objects");
    fi;
    if not IsNormal(c.group, H) then
        return rec(status := "no", reason := "some components have no invertible object");
    fi;

    projection := NaturalHomomorphismByNormalSubgroup(c.group, H);
    quotient := Range(projection);
    elements := AsSSortedList(quotient);
    candidates := Filtered(c.simples, s -> s.stabilizer = H);
    fibers := List(elements, q -> List(Filtered(candidates,
        s -> Image(projection, s.grade) = q), s -> s.id));
    if ForAny(fibers, IsEmpty) then
        return rec(status := "no", reason := "some components have no invertible object");
    fi;

    sections := FG2VecSection(c, quotient, projection,
                              List(candidates, s -> s.id), fibers, elements);
    if sections = fail then
        return rec(status := "no", reason := "the group of invertible objects does not split over the components");
    fi;

    dual := FG2DualData(H);
    model := rec(context := c, projection := projection, elements := elements,
                 bar := FG2BarData(H), pairs := List(elements, q -> []),
                 object := q -> c.simples[sections[Position(elements, q)]]);
    postnikov := function(q, r, s)
        local grades;
        if One(quotient) in [q, r, s] then
            return One(dual.group);
        fi;
        grades := List([q, r, s], t -> model.object(t).grade);
        return dual.element(List(dual.generators, a ->
            FG2VecPostnikovPhase(model, grades, a)));
    end;
    action := function(q, chi)
        return dual.action(model.object(q).grade, chi);
    end;
    return rec(status := "yes", data := rec(pi1 := quotient, pi2 := dual.group,
        action := action, postnikov := postnikov, dual := dual,
        lift := q -> model.object(q).grade,
        objectId := q -> model.object(q).id,
        evaluate := dual.evaluate));
end);



