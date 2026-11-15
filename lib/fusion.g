# The action on a grade is (a,b): g -> a*g*b^-1.
# All cochains here are chronological and have values in Q/Z.

FG2ZeroPhase := tuple -> 0;

Fusion2Inhomogeneous := function(cochain)
    if not IsFunction(cochain) then
        Error("expected an inhomogeneous cochain function of one list");
    fi;
    return tuple -> cochain(Reversed(tuple));
end;

# Cochain indices are positional, so this works for permutation, pc and other
# finite GAP groups without assigning a group-specific meaning to coordinates.
FG2MemoPhase := function(group, cochain)
    local identity, elements, width, values;
    if cochain = fail then
        return FG2ZeroPhase;
    fi;
    identity := One(group);
    elements := Filtered(AsSSortedList(group), a -> a <> identity);
    width := Length(elements);
    values := SparseHashTable(IdFunc);
    return function(tuple)
        local index, a, value;
        if identity in tuple then
            return 0;
        fi;
        index := 0;
        for a in tuple do
            index := width * index + PositionSorted(elements, a) - 1;
        od;
        index := index + 1;
        value := LookupDictionary(values, index);
        if value = fail then
            value := cochain(tuple);
            if not IsRat(value) then
                Error("cochain callbacks must return an exact GAP rational");
            fi;
            value := FG2Mod1(value);
            AddDictionary(values, index, value);
        fi;
        return value;
    end;
end;

FG2DifferentialAt := function(cochain, tuple)
    local n, value, i, face;
    n := Length(tuple);
    value := cochain(tuple{[2..n]}) + (-1)^n * cochain(tuple{[1..n-1]});
    for i in [1..n-1] do
        # Chronological arrows a_i, a_(i+1) compose as a_(i+1)*a_i.
        face := Concatenation(tuple{[1..i-1]},
                             [tuple[i+1] * tuple[i]], tuple{[i+2..n]});
        value := value + (-1)^i * cochain(face);
    od;
    return FG2Mod1(value);
end;

FG2CheckQuintuples := function(context)
    local elements, check;
    elements := Filtered(AsSSortedList(context.group), a -> a <> context.one);
    check := function(prefix)
        local a;
        if Length(prefix) = 5 then
            if FG2DifferentialAt(context.pi, prefix) <> 0 then
                Error("pi is not a 4-cocycle at ", prefix);
            fi;
            return;
        fi;
        for a in elements do
            check(Concatenation(prefix, [a]));
        od;
    end;
    check([]);
end;

# The signed edge prism has shuffles HVVV, VHVV, VVHV, VVVH.
FG2Edge := function(context, grade, u, v, w)
    local g1, g2, g3;
    if not context.twisted then
        return 0;
    fi;
    g1 := u[1] * grade / u[2];
    g2 := v[1] * g1 / v[2];
    g3 := w[1] * g2 / w[2];
    return FG2Mod1(
          context.pi([grade, u[1], v[1], w[1]])
        - context.pi([u[2], g1, v[1], w[1]])
        + context.pi([u[2], v[2], g2, w[1]])
        - context.pi([u[2], v[2], w[2], g3])
        - context.psi([u[1], v[1], w[1]])
        + context.psi([u[2], v[2], w[2]]));
end;

# The two triples fix both input grades, so every horizontal edge label is
# constant along its column. The six shuffles are in lexicographic H/V order.
FG2Triangle := function(context, g, f, u, v)
    if not context.twisted then
        return 0;
    fi;
    return FG2Mod1(
          context.pi([f, g, u[1], v[1]])
        - context.pi([f, u[2], g, v[1]])
        + context.pi([f, u[2], v[2], g])
        + context.pi([u[3], f, g, v[1]])
        - context.pi([u[3], f, v[2], g])
        + context.pi([u[3], v[3], f, g]));
end;

# Transport a stabilizer cochain from grade g along q=(a,b). The arguments x,y
# are in the source stabilizer (left projections). This is P_q(alpha); a
# coboundary may be dropped because only the label's cohomology class matters.
FG2Transport := function(context, g, q, x, y)
    local u, v, uTarget, vTarget;
    if not context.twisted or q = [context.one, context.one] then
        return 0;
    fi;
    u := [x, x^g];
    v := [y, y^g];
    uTarget := [u[1]^(q[1]^-1), u[2]^(q[2]^-1)];
    vTarget := [v[1]^(q[1]^-1), v[2]^(q[2]^-1)];
    return FG2Mod1(
          FG2Edge(context, g, q, uTarget, vTarget)
        - FG2Edge(context, g, u, q, vTarget)
        + FG2Edge(context, g, u, v, q));
end;

FG2Difference := function(left, right)
    return List([1..Length(left)], i -> FG2Mod1(left[i] - right[i]));
end;

FG2AtTarget := function(context, grade, sourceValue, arrow, targetPair)
    local x, y;
    x := targetPair[1]^arrow[1];
    y := targetPair[2]^arrow[1];
    return FG2Mod1(sourceValue(x, y) +
                   FG2Transport(context, grade, arrow, x, y));
end;

FG2AddStabilizer := function(context, sector, group)
    local data, g, triples, base, entry, representatives, normalizer, cocycle,
          values, key, id, a, arrow, transported;
    data := FG2BarData(group);
    g := sector.grade;
    if context.twisted then
        triples := FG2BarTuples(data, 3);
        base := FG2Trivialize3(data, List(triples, t -> FG2Edge(context, g,
            [t[1], t[1]^g], [t[2], t[2]^g], [t[3], t[3]^g])));
        if base = fail then
            return;
        fi;
    else
        base := List(data.pairs, p -> 0);
    fi;
    entry := rec(stabilizer := group, data := data, base := base,
                 keys := [], ids := []);
    Add(sector.stabilizers, entry);
    representatives := FG2H2Representatives(data);
    if Length(representatives) > 1 then
        normalizer := AsSSortedList(Normalizer(sector.degreeStabilizer, group));
    else
        normalizer := [context.one];
    fi;
    for cocycle in representatives do
        key := FG2H2Key(data, cocycle);
        if not key in entry.keys then
            values := List([1..Length(base)], i -> FG2Mod1(base[i] + cocycle[i]));
            id := Length(context.simples) + 1;
            Add(context.simples, rec(id := id, grade := g, stabilizer := group,
                cochain := values, pairs := data.pairs, classKey := key, data := data));
            for a in normalizer do
                arrow := [a, a^g];
                transported := List(data.pairs, p -> FG2AtTarget(context, g,
                    function(x, y)
                        return FG2BarValue(data, values, [x, y]);
                    end, arrow, p));
                key := FG2H2Key(data, FG2Difference(transported, base));
                if not key in entry.keys then
                    Add(entry.keys, key);
                    Add(entry.ids, id);
                fi;
            od;
        fi;
    od;
end;

FG2SetTrivialization := function(context, psi)
    local data, tuples, restriction, values;
    if not context.twisted then
        context.psi := FG2ZeroPhase;
        return;
    fi;
    data := FG2BarData(context.subgroup);
    tuples := FG2BarTuples(data, 4);
    restriction := List(tuples, context.pi);
    if psi = fail then
        if ForAll(restriction, a -> a = 0) then
            context.psi := FG2ZeroPhase;
            return;
        fi;
        values := FG2Trivialize4(data, restriction);
        if values = fail then
            Error("pi restricts to a nonzero H^4(H,Q/Z) class: no psi exists");
        fi;
        context.psi := tuple -> FG2BarValue(data, values, tuple);
    else
        context.psi := FG2MemoPhase(context.subgroup, psi);
        if not ForAll([1..Length(tuples)],
            i -> FG2DifferentialAt(context.psi, tuples[i]) = restriction[i]) then
            Error("psi does not satisfy d psi = pi restricted to H");
        fi;
    fi;
end;

Fusion2Category := function(arg)
    local group, subgroup, pi, psi, context, validate, dc, grade, sector, class;
    if Length(arg) < 2 or Length(arg) > 4 then
        Error("usage: Fusion2Category(G, H[, pi[, psi]])");
    fi;
    group := arg[1];
    subgroup := arg[2];
    if not IsGroup(group) or not IsFinite(group)
        or not IsGroup(subgroup) or not IsSubgroup(group, subgroup) then
        Error("expected a finite group G and a subgroup H of G");
    fi;
    pi := fail;
    psi := fail;
    if Length(arg) >= 3 then pi := arg[3]; fi;
    if Length(arg) = 4 then psi := arg[4]; fi;
    if (pi <> fail and not IsFunction(pi))
        or (psi <> fail and not IsFunction(psi)) then
        Error("pi and psi must be functions of one list or fail");
    fi;
    context := rec(group := group, subgroup := subgroup, one := One(group),
        elementsH := AsSSortedList(subgroup), pi := FG2MemoPhase(group, pi),
        twisted := pi <> fail or psi <> fail, simples := [], sectors := []);
    validate := ValueOption("checkCocycle");
    if validate <> fail and not IsBool(validate) then
        Error("checkCocycle must be true or false");
    fi;
    if pi <> fail and validate <> false then
        FG2CheckQuintuples(context);
    fi;
    FG2SetTrivialization(context, psi);
    for dc in DoubleCosets(group, subgroup, subgroup) do
        grade := Representative(dc);
        if context.one in dc then grade := context.one; fi;
        sector := rec(grade := grade, doubleCoset := dc, stabilizers := [],
            degreeStabilizer := Intersection(subgroup, subgroup^(grade^-1)));
        for class in ConjugacyClassesSubgroups(sector.degreeStabilizer) do
            FG2AddStabilizer(context, sector, Representative(class));
        od;
        Add(context.sectors, sector);
    od;
    return context;
end;


FG2MatchLabel := function(context, grade, group, getValue)
    local sector, a, b, entry, arrow, transported, key, index;
    sector := First(context.sectors, s -> grade in s.doubleCoset);
    for a in context.elementsH do
        b := sector.grade^-1 * a * grade;
        if b in context.subgroup then
            entry := First(sector.stabilizers, t ->
                           t.stabilizer = group^(a^-1));
            if entry <> fail then
                arrow := [a, b];
                transported := List(entry.data.pairs, p ->
                    FG2AtTarget(context, grade, getValue, arrow, p));
                key := FG2H2Key(entry.data, FG2Difference(transported, entry.base));
                index := Position(entry.keys, key);
                if index = fail then
                    Error("internal error: output cochain has no simple label");
                fi;
                return entry.ids[index];
            fi;
        fi;
    od;
    Error("internal error: output stabilizer has no simple label");
end;

# Mackey representatives are double cosets of the projected stabilizers
# L^g \ H / J. The lift of a into H^3 is (a, a^g, a^(g*h*f)).
FG2ProductTerm := function(context, first, second, h)
    local g, f, grade, stabilizer, getValue;
    g := first.grade;
    f := second.grade;
    grade := g * h * f;
    stabilizer := Intersection(first.stabilizer,
                               second.stabilizer^((g*h)^-1));
    getValue := function(a, b)
        local aMiddle, bMiddle, x, y;
        aMiddle := a^g;
        bMiddle := b^g;
        x := aMiddle^h;
        y := bMiddle^h;
        return FG2Mod1(
              FG2BarValue(first.data, first.cochain, [a, b])
            + FG2BarValue(second.data, second.cochain, [x, y])
            + FG2Transport(context, f, [h, context.one], x, y)
            + FG2Triangle(context, g, h*f, [a, aMiddle, a^grade],
                                          [b, bMiddle, b^grade]));
    end;
    return FG2MatchLabel(context, grade, stabilizer, getValue);
end;

Fusion2Product := function(context, i, j)
    local first, second, dc, ids;
    if not IsInt(i) or not IsInt(j) or i < 1 or j < 1
        or i > Length(context.simples) or j > Length(context.simples) then
        Error("i and j must be simple-object ids in context.simples");
    fi;
    first := context.simples[i];
    second := context.simples[j];
    ids := [];
    for dc in DoubleCosets(context.subgroup, first.stabilizer^first.grade,
                           second.stabilizer) do
        Add(ids, FG2ProductTerm(context, first, second, Representative(dc)));
    od;
    return List(Collected(ids),
                pair -> rec(id := pair[1], multiplicity := pair[2]));
end;

Fusion2Table := function(context)
    local ids;
    ids := [1..Length(context.simples)];
    return List(ids, i -> List(ids, j -> Fusion2Product(context, i, j)));
end;

Fusion2PrintTable := function(context)
    local object, i, j, summands, term, separator;
    Print("Simple objects (grade, stabilizer generators and H2 class key):\n");
    for object in context.simples do
        Print("  S", object.id, ": ", object.grade, "  ",
              GeneratorsOfGroup(object.stabilizer));
        if not IsEmpty(object.classKey) then
            Print("  H2=", object.classKey);
        fi;
        Print("\n");
    od;
    Print("Products:\n");
    for i in [1..Length(context.simples)] do
        for j in [1..Length(context.simples)] do
            summands := Fusion2Product(context, i, j);
            Print("  S", i, " * S", j, " = ");
            separator := "";
            for term in summands do
                Print(separator);
                if term.multiplicity > 1 then
                    Print(term.multiplicity, " ");
                fi;
                Print("S", term.id);
                separator := " + ";
            od;
            Print("\n");
        od;
    od;
end;



