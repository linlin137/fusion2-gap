# Recognition and relative cochain witnesses for finite 2-group models.
# Public action and Postnikov functions use ordinary group multiplication order.
# Ambient cochain witnesses use the chronological order of Fusion2Category.

FG2DualData := function(group)
    local generators, orders, elements, coordinates, exponents, member,
          indices, data;
    generators := IndependentGeneratorsOfAbelianGroup(group);
    orders := List(generators, Order);
    elements := AsSSortedList(group);
    coordinates := [];
    indices := [1..Length(generators)];
    if IsEmpty(indices) then
        coordinates := [[]];
    else
        for exponents in Cartesian(List(orders, order -> [0..order-1])) do
            member := Product(indices, i -> generators[i]^exponents[i],
                              One(group));
            coordinates[PositionSorted(elements, member)] := exponents;
        od;
    fi;
    data := rec(group := group, generators := generators, orders := orders);
    data.coordinates := n -> coordinates[PositionSorted(elements, n)];
    data.element := function(phases)
        local powers;
        powers := List(indices, i -> FG2Mod1(phases[i]) * orders[i]);
        if not ForAll(powers, IsInt) then
            Error("internal error: the proposed phase is not a character");
        fi;
        return Product(indices, i -> generators[i]^powers[i], One(group));
    end;
    data.evaluate := function(chi, n)
        local values, powers;
        values := data.coordinates(chi);
        powers := data.coordinates(n);
        return FG2Mod1(Sum(indices, i -> values[i]*powers[i]/orders[i], 0));
    end;
    data.action := function(lift, chi)
        return data.element(List(generators, n -> data.evaluate(chi, n^lift)));
    end;
    return data;
end;

# Fit the Decoppet--Yu split model by solving one system of phase equations.
# If allowInflation is true, the ambient model includes inflation of pi|K.
# The chosen ambient gauge xi agrees with the input psi on the gauged subgroup.
FG2FitPostnikov := function(context, normal, complement, allowInflation)
    local g, h, dual, groupBar, quotientBar, triples, quads, k, n, member,
          elements, projection, coordinates, q, nCoords, inflate, extend,
          unknowns, lambdaColumns, lambdaCount, rank, periods, rhs, d, block,
          termsAt, solution, i, gauge, postnikov, standardBeta, modelPhase;
    g := context.group;
    h := context.subgroup;
    dual := FG2DualData(normal);
    groupBar := FG2BarData(g);
    quotientBar := FG2BarData(complement);
    triples := FG2BarTuples(groupBar, 3);
    quads := FG2BarTuples(groupBar, 4);
    elements := AsSSortedList(g);
    projection := [];
    coordinates := [];
    for k in AsSSortedList(complement) do
        for n in AsSSortedList(normal) do
            member := PositionSorted(elements, k*n);
            projection[member] := k;
            coordinates[member] := dual.coordinates(n);
        od;
    od;
    q := t -> projection[PositionSorted(elements, t)];
    nCoords := t -> coordinates[PositionSorted(elements, t)];
    rank := Length(dual.orders);
    unknowns := Filtered([1..Length(triples)],
                         i -> not ForAll(triples[i], t -> t in h));
    lambdaColumns := ListWithIdenticalEntries(Length(triples), 0);
    for i in [1..Length(unknowns)] do
        lambdaColumns[unknowns[i]] := i;
    od;
    lambdaCount := Length(unknowns);

    inflate := FG2ZeroPhase;
    if allowInflation then
        inflate := tuple -> context.pi(List(tuple, q));
    fi;
    extend := function(tuple)
        if ForAll(tuple, t -> t in h) then
            return context.psi(tuple);
        fi;
        return 0;
    end;
    rhs := List(quads, tuple -> FG2Mod1(context.pi(tuple) -
        inflate(tuple) - FG2DifferentialAt(extend, tuple)));
    # The relative H^3 is killed by |G||H| by the long exact sequence.
    # Thus a gauge can be chosen with this period once the beta periods and
    # the right hand side denominators are included.
    d := Lcm(Concatenation([1], dual.orders, List(rhs, DenominatorRat)));
    periods := ListWithIdenticalEntries(lambdaCount, d * Size(g) * Size(h));
    for i in [1..Length(quotientBar.triples)] do
        Append(periods, dual.orders);
    od;

    block := function(qs)
        return lambdaCount + rank * (FG2WordIndex(Length(quotientBar.elements),
            List(qs, v -> Position(quotientBar.elements, v))) - 1);
    end;
    termsAt := function(i)
        local tuple, result, term, qs, first, offset, j;
        tuple := quads[i];
        result := [];
        for term in FG2BoundaryTerms(groupBar, tuple) do
            if lambdaColumns[term[1]] <> 0 then
                Add(result, [lambdaColumns[term[1]], term[2]]);
            fi;
        od;
        if rank <> 0 then
            # In ordinary order DY's formula is n1(beta(q2,q3,q4)),
            # with the right normal coordinate g1=q1*n1.
            qs := List([3,2,1], j -> q(tuple[j]));
            first := nCoords(tuple[4]);
            if not quotientBar.identity in qs and ForAny(first, v -> v <> 0) then
                offset := block(qs);
                for j in [1..rank] do
                    if first[j] <> 0 then Add(result, [offset+j, first[j]]); fi;
                od;
            fi;
        fi;
        return result;
    end;
    solution := FG2SolvePhaseRows(Length(periods), rhs, termsAt, periods);
    if solution = fail then
        return fail;
    fi;

    gauge := function(tuple)
        local c;
        if groupBar.identity in tuple then return 0; fi;
        if ForAll(tuple, t -> t in h) then return context.psi(tuple); fi;
        c := FG2WordIndex(Length(groupBar.elements),
            List(tuple, t -> Position(groupBar.elements, t)));
        return solution[lambdaColumns[c]];
    end;
    postnikov := function(x, y, z)
        local offset;
        if rank = 0 or quotientBar.identity in [x,y,z] then
            return One(normal);
        fi;
        offset := block([x,y,z]);
        return dual.element(solution{[offset+1..offset+rank]});
    end;
    standardBeta := function(tuple)
        local character, powers, normalPowers;
        character := postnikov(q(tuple[3]), q(tuple[2]), q(tuple[1]));
        powers := dual.coordinates(character);
        normalPowers := nCoords(tuple[4]);
        return FG2Mod1(Sum([1..rank], i ->
            powers[i] * normalPowers[i] / dual.orders[i], 0));
    end;
    modelPhase := tuple -> FG2Mod1(standardBeta(tuple) + inflate(tuple));
    return rec(pi1 := complement, pi2 := dual.group, action := dual.action,
        postnikov := postnikov, evaluate := dual.evaluate, normalFactor := normal,
        ambientGauge := gauge, ambientModelCocycle := modelPhase);
end;

FG2RecognizeRep := function(context)
    local g, h, class, normal, model, hasComplement;
    g := context.group;
    h := context.subgroup;
    hasComplement := false;
    for class in ConjugacyClassesSubgroups(g) do
        normal := Representative(class);
        if Size(normal)*Size(h) = Size(g) and IsAbelian(normal)
            and IsNormal(g, normal) and Size(Intersection(normal, h)) = 1 then
            hasComplement := true;
            model := FG2FitPostnikov(context, normal, h, false);
            if model <> fail then
                model.normalComplement := normal;
                return rec(status := "yes", data := model);
            fi;
        fi;
    od;
    if not hasComplement then
        return rec(status := "no", reason := "H has no abelian normal complement");
    fi;
    return rec(status := "no",
        reason := "the relative cocycle matches no Postnikov model on any abelian normal complement of H");
end;

DeclareGlobalFunction("FG2RecognizeVec");

# Add a concrete inflation representative wherever a split model is found.
FG2VecTwist := function(context, vec)
    local g, h, complement, model;
    if vec.status <> "yes" then return vec; fi;
    if IsBound(vec.data.twistStatus) then return vec; fi;
    g := context.group;
    h := context.subgroup;
    # A match witnesses an equivalence for the chosen complement, even when
    # a different splitting of the invertible objects also exists.
    for complement in ComplementClassesRepresentatives(g, h) do
        model := FG2FitPostnikov(context, h, complement, true);
        if model <> fail then
            model.twist := tuple -> context.pi(Reversed(tuple));
            model.twistStatus := "inflated";
            model.ambientComplement := complement;
            model.sectionWitness := vec.data;
            vec.data := model;
            return vec;
        fi;
    od;
    vec.data.twistStatus := "notComputed";
    return vec;
end;

Fusion2Recognize := function(arg)
    local context, vec;
    if Length(arg) = 1 and IsRecord(arg[1]) and IsBound(arg[1].simples) then
        context := arg[1];
    else
        context := CallFuncList(Fusion2Category, arg);
    fi;
    vec := FG2VecTwist(context, FG2RecognizeVec(context));
    return rec(vec := vec, rep := FG2RecognizeRep(context));
end;


# Representatives of the relative cochain gauge classes for the fixed pair.
# Indexing is by Smith coordinates, with no quotient by Aut(G,H).
Fusion2RecognizeAll := function(g, h)
    local classes, result, entry, context, models;
    if not IsGroup(g) or not IsFinite(g) or not IsGroup(h)
        or not IsSubgroup(g, h) then
        Error("expected a finite group G and a subgroup H of G");
    fi;
    classes := FG2RelativeH4Representatives(g, h);
    result := [];
    for entry in classes do
        context := Fusion2Category(g, h, entry.pi, FG2ZeroPhase
                                   : checkCocycle := false);
        models := Fusion2Recognize(context);
        Add(result, rec(pi := entry.pi, psi := FG2ZeroPhase,
            coordinates := entry.coordinates, orders := entry.orders,
            vec := models.vec, rep := models.rep));
    od;
    return result;
end;

Fusion2PrintRecognition := function(result)
    local entry, name, model, q, a, support, printed, triple, value;
    for name in ["vec", "rep"] do
        entry := result.(name);
        if name = "vec" then
            Print("2Vect: ");
        else
            Print("2Rep: ");
        fi;
        Print(entry.status, "\n");
        if entry.status = "no" then
            Print("  ", entry.reason, "\n");
        else
            model := entry.data;
            Print("  Pi1 = ", StructureDescription(model.pi1), "\n");
            Print("  Pi2 = ", StructureDescription(model.pi2), "\n");
            Print("  action on generators:\n");
            for q in GeneratorsOfGroup(model.pi1) do
                for a in GeneratorsOfGroup(model.pi2) do
                    Print("    ", q, " acts on ", a, " by ",
                          model.action(q,a), "\n");
                od;
            od;
            support := Filtered(AsSSortedList(model.pi1), q -> q <> One(model.pi1));
            Print("  nonidentity Postnikov values:\n");
            printed := false;
            if not IsEmpty(support) then
                for triple in IteratorOfCartesianProduct(support,support,support) do
                    value := CallFuncList(model.postnikov, triple);
                    if value <> One(model.pi2) then
                        Print("    ", triple, " -> ", value, "\n");
                        printed := true;
                    fi;
                od;
            fi;
            if not printed then Print("    none\n"); fi;
            if IsBound(model.twistStatus) then
                Print("  4-cocycle: ", model.twistStatus, "\n");
            fi;
        fi;
    od;
end;


