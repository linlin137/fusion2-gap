# Run from the project root with: gap -q -b -T tests/testall.g
Read("init.g");

(function()
    local check, expectError, verifyAxioms, rank, labelFor, assertProduct,
          verifyCentral, compareSimpleLabels, coordinate, cup, differential,
          u, v, x, G, H, category, table, unitId, freeId, otherId, obj, a, b,
          twistedPi, kappa, gaugePi, gaugeCategory, gaugeAuto, invertibles,
          odd, squares, lines, oddLines, neutralLines, L, label, specs, entry,
          s, r, D, K, psi, coordinate3, mu3, term, value;

    check := function(ok, message)
        if not ok then
            Print("FAIL: ", message, "\n");
            QUIT_GAP(1);
        fi;
    end;

    expectError := function(action, message)
        local savedSilence, savedBreak, result;
        savedSilence := SilentNonInteractiveErrors;
        savedBreak := BreakOnError;
        SilentNonInteractiveErrors := true;
        BreakOnError := false;
        result := CALL_WITH_CATCH(action, []);
        BreakOnError := savedBreak;
        SilentNonInteractiveErrors := savedSilence;
        check(not result[1], message);
    end;

    verifyAxioms := function(cat, tbl)
        local n, ids, units, i, j, k, t, s, left, right;
        n := Length(cat.simples);
        ids := [1..n];
        units := Filtered(ids, i -> ForAll(ids, j ->
            tbl[i][j] = [rec(id := j, multiplicity := 1)] and
            tbl[j][i] = [rec(id := j, multiplicity := 1)]));
        check(Length(units) = 1, "there must be exactly one unit");
        for i in ids do
            for j in ids do
                for k in ids do
                    left := List(ids, i -> 0);
                    right := List(ids, i -> 0);
                    for t in tbl[i][j] do
                        for s in tbl[t.id][k] do
                            left[s.id] := left[s.id] +
                                t.multiplicity * s.multiplicity;
                        od;
                    od;
                    for t in tbl[j][k] do
                        for s in tbl[i][t.id] do
                            right[s.id] := right[s.id] +
                                t.multiplicity * s.multiplicity;
                        od;
                    od;
                    check(left = right, "associativity of the fusion table");
                od;
            od;
        od;
        return units[1];
    end;

    rank := obj -> Size(obj.stabilizer);

    labelFor := function(cat, predicate)
        local candidates;
        candidates := Filtered(cat.simples, predicate);
        check(Length(candidates) = 1, "expected a unique simple label");
        return candidates[1].id;
    end;

    assertProduct := function(tbl, left, right, target, multiplicity)
        check(tbl[left][right] = [rec(id := target, multiplicity := multiplicity)],
            "unexpected fusion multiplicity or output label");
    end;

    verifyCentral := function(cat, tbl, H)
        local a, b, term, output, common, degree;
        for a in cat.simples do
            for b in cat.simples do
                check(Length(tbl[a.id][b.id]) = 1,
                    "central split product has one isomorphism class of summands");
                term := tbl[a.id][b.id][1];
                output := cat.simples[term.id];
                common := Intersection(a.stabilizer, b.stabilizer);
                check(output.stabilizer = common, "diagonal stabilizer intersection");
                check(term.multiplicity = Size(H) * Size(common) / (rank(a) * rank(b)),
                    "diagonal orbit count");
                degree := a.grade * b.grade;
                check(output.grade * degree^-1 in H, "product of quotient grades");
            od;
        od;
    end;

    compareSimpleLabels := function(cat, other, H)
        local tbl, otherTbl, mapping, a, b, image;
        check(Length(cat.simples) = Length(other.simples),
            "same number of gauge-equivalent labels");
        mapping := List(cat.simples, a -> labelFor(other, b ->
            b.grade in DoubleCoset(H, a.grade, H) and b.stabilizer = a.stabilizer));
        tbl := Fusion2Table(cat);
        otherTbl := Fusion2Table(other);
        for a in cat.simples do
            for b in cat.simples do
                image := List(tbl[a.id][b.id], t ->
                    [mapping[t.id], t.multiplicity]);
                check(Set(image) = Set(List(otherTbl[mapping[a.id]][mapping[b.id]],
                    t -> [t.id, t.multiplicity])), "gauge-equivalent fusion rules");
            od;
        od;
    end;

    coordinate := function(g, point)
        if point ^ g = point then
            return 0;
        fi;
        return 1;
    end;

    cup := function(words)
        return Fusion2Inhomogeneous(args ->
            Sum(words, word -> Product([1..4],
                i -> coordinate(args[i], word[i]))) / 2);
    end;

    # Normalized chronological nerve coboundary of a three-cochain.
    differential := function(f, tuple)
        return f(tuple{[2,3,4]})
            - f([tuple[2] * tuple[1], tuple[3], tuple[4]])
            + f([tuple[1], tuple[3] * tuple[2], tuple[4]])
            - f([tuple[1], tuple[2], tuple[4] * tuple[3]])
            + f(tuple{[1,2,3]});
    end;

    # Pointed case over a nonabelian group. This distinguishes g*h from h*g.
    G := SymmetricGroup(3);
    H := TrivialSubgroup(G);
    category := Fusion2Category(G, H);
    table := Fusion2Table(category);
    check(Length(category.simples) = Size(G), "one simple per point of G");
    for a in category.simples do
        for b in category.simples do
            label := labelFor(category, obj -> obj.grade = a.grade * b.grade);
            assertProduct(table, a.id, b.id, label, 1);
        od;
    od;
    verifyAxioms(category, table);

    # Nonnormal subgroup from the paper. D^2 is supported on two double cosets.
    H := Subgroup(G, [(1,2)]);
    category := Fusion2Category(G, H);
    table := Fusion2Table(category);
    check(Length(category.simples) = 3, "three simple objects for S3/C2");
    unitId := labelFor(category, a -> rank(a) = 2);
    freeId := labelFor(category, a -> rank(a) = 1 and a.grade in H);
    otherId := labelFor(category, a -> not a.grade in H);
    check(unitId = verifyAxioms(category, table), "S3 identity label");
    assertProduct(table, freeId, freeId, freeId, 2);
    assertProduct(table, freeId, otherId, otherId, 2);
    check(Set(List(table[otherId][otherId], t -> [t.id, t.multiplicity])) =
        Set([[freeId,1], [otherId,1]]), "D squared is X plus D");
    check(Fusion2Product(category, otherId, otherId) = table[otherId][otherId],
        "sparse single product agrees with table");

    # Gauge the nonnormal case by a 3-cochain with asymmetric rational phases.
    # These phases detect sign/order mistakes that are invisible with signs.
    s := (1,2);
    r := (1,2,3);
    kappa := function(tuple)
        if tuple = [s,s,s] then
            return 1/3;
        elif tuple = [s,r,s] then
            return 1/5;
        elif tuple = [r,s,r^-1] then
            return 1/7;
        fi;
        return 0;
    end;
    gaugePi := tuple -> differential(kappa, tuple);
    gaugeCategory := Fusion2Category(G, H, gaugePi, kappa);
    compareSimpleLabels(category, gaugeCategory, H);

    u := (1,2);
    v := (3,4);
    x := (5,6);
    G := Group(u, v, x);
    H := Subgroup(G, [u]);
    twistedPi := cup([[5,1,1,1]]);
    category := Fusion2Category(G, H, twistedPi);
    table := Fusion2Table(category);
    check(Length(category.simples) = 6, "x u^3 has six simples");
    invertibles := Filtered(category.simples, a -> rank(a) = 2);
    check(Length(invertibles) = 2 and
        ForAll(invertibles, a -> coordinate(a.grade,5) = 0),
        "edge obstruction in the odd x-grades");
    verifyCentral(category, table, H);
    verifyAxioms(category, table);

    # Gauge by a cochain with non-real phases. pi|H becomes a nonzero exact
    # four-cochain, so both explicit and automatic trivialization are tested.
    kappa := function(tuple)
        if tuple = [u,u,u] then
            return 1/3;
        fi;
        return 0;
    end;
    gaugePi := tuple -> twistedPi(tuple) + differential(kappa, tuple);
    check(gaugePi([u,u,u,u]) = 2/3, "fixture needs nonzero restriction");
    gaugeCategory := Fusion2Category(G, H, gaugePi, kappa);
    compareSimpleLabels(category, gaugeCategory, H);
    gaugeAuto := Fusion2Category(G, H, gaugePi);
    compareSimpleLabels(category, gaugeAuto, H);
    expectError({} -> Fusion2Category(G, H, gaugePi, tuple -> 0),
        "an incorrect chosen trivialization must be rejected");
    expectError({} -> Fusion2Category(G, H, tuple ->
        1/3 * coordinate(tuple[1],1) * (1-coordinate(tuple[1],3)) *
        Product(tuple{[2..4]}, g -> coordinate(g,1))),
        "a four-cochain with nonzero coboundary must be rejected");

    # x^2 u v leaves all simples but distinguishes a nontrivial class in H^2.
    H := Subgroup(G, [u,v]);
    expectError({} -> Fusion2Category(G, H, cup([[1,1,1,3]])),
        "a nontrivial restriction class cannot be trivialized");
    category := Fusion2Category(G, H, cup([[5,5,1,3]]));
    table := Fusion2Table(category);
    check(Length(category.simples) = 12, "x^2 u v has twelve simples");
    verifyCentral(category, table, H);
    unitId := verifyAxioms(category, table);
    invertibles := Filtered(category.simples, a -> rank(a) = 4);
    odd := Filtered(invertibles, a -> not a.grade in H);
    check(Length(invertibles) = 4 and Length(odd) = 2,
        "expected two singleton labels per grade");
    squares := List(odd, a -> table[a.id][a.id][1].id);
    check(squares[1] = squares[2] and squares[1] <> unitId,
        "odd invertible objects have order four in the (2,2) example");
    assertProduct(table, squares[1], squares[1], unitId, 1);

    category := Fusion2Category(G, H);
    table := Fusion2Table(category);
    unitId := verifyAxioms(category, table);
    check(Length(category.simples) = 12, "untwisted rank-two example has twelve simples");
    verifyCentral(category, table, H);
    for obj in Filtered(category.simples, a -> rank(a) = 4) do
        assertProduct(table, obj.id, obj.id, unitId, 1);
    od;

    # The odd-line obstructions detect all three possible simple counts.
    lines := List([u,v,u*v], h -> Subgroup(H, [h]));
    specs := [
        rec(words := [[5,1,1,3]], oddLines := [1,2], count := 9),
        rec(words := [[5,1,1,1]], oddLines := [2], count := 8),
        rec(words := [[5,1,1,1],[5,1,1,3],[5,3,3,3]],
            oddLines := [], count := 7)
    ];
    for entry in specs do
        category := Fusion2Category(G, H, cup(entry.words));
        table := Fusion2Table(category);
        check(Length(category.simples) = entry.count,
            "obstructed rank-two simple count");
        verifyCentral(category, table, H);
        verifyAxioms(category, table);
        neutralLines := Filtered(category.simples, a -> a.grade in H and rank(a) = 2);
        oddLines := Filtered(category.simples, a -> not a.grade in H and rank(a) = 2);
        check(Length(neutralLines) = 3, "all neutral lines occur");
        check(Set(List(oddLines, a -> Position(lines, a.stabilizer))) =
            entry.oddLines, "odd line stabilizers match the obstruction");
        check(ForAll(category.simples, a -> a.grade in H or rank(a) < 4),
            "odd full-stabilizer labels are absent");
        for obj in oddLines do
            L := obj.stabilizer;
            label := labelFor(category, a -> a.grade in H and a.stabilizer = L);
            assertProduct(table, obj.id, obj.id, label, 2);
        od;
    od;

    # H=G gives 2Rep(C2^3). The full stabilizer has eight H^2-labels.
    category := Fusion2Category(G, G);
    table := Fusion2Table(category);
    check(Length(category.simples) = 30, "2Rep(C2^3) has thirty simples");
    verifyCentral(category, table, G);
    unitId := verifyAxioms(category, table);
    invertibles := Filtered(category.simples, a -> rank(a) = 8);
    check(Length(invertibles) = 8, "expected eight alternating-form labels");
    for obj in invertibles do
        assertProduct(table, obj.id, obj.id, unitId, 1);
    od;

    # D8 = C2^2 semidirect C2, with the outer involution swapping u and v.
    # The nonzero subgroup cochain is independent of the ambient twist.
    D := Group(u, v, (1,3)(2,4));
    K := Subgroup(D, [u,v]);
    L := Subgroup(K, [u*v]);
    psi := tuple -> Product(tuple, g -> coordinate(g,1)) / 2;
    category := Fusion2Category(D, K, fail, psi);
    table := Fusion2Table(category);
    check(Length(category.simples) = 8, "subgroup twist on D8 has eight simples");
    check(Length(Filtered(category.simples, a -> not a.grade in K)) = 2,
        "odd component has only a free label and a diagonal-line label");
    odd := labelFor(category, a -> not a.grade in K and a.stabilizer = L);
    label := labelFor(category, a -> a.grade in K and a.stabilizer = L);
    assertProduct(table, odd, odd, label, 2);
    verifyAxioms(category, table);

    # A genuine order-three triangle correction. The two-cocycle on C3
    # counts the carry of two quotient coordinates. The other factors are
    # characters of H. This verifies the sign convention beyond +/-1 phases.
    x := (1,2,3);
    u := (4,5,6);
    v := (7,8,9);
    G := Group(x,u,v);
    H := Subgroup(G,[u,v]);
    coordinate3 := function(g, point)
        return Position([point..point+2], point ^ g)-1;
    end;
    mu3 := Fusion2Inhomogeneous(args ->
        QuoInt(coordinate3(args[1],1) + coordinate3(args[2],1), 3)
        * coordinate3(args[3],4) * coordinate3(args[4],7) / 3);
    category := Fusion2Category(G, H, mu3 : checkCocycle := false);
    check(Length(category.simples) = 24, "order-three example has 24 simples");
    obj := First(category.simples, a ->
        coordinate3(a.grade,1) = 1 and rank(a) = 9);
    check(obj <> fail, "full-stabilizer label in quotient grade one");
    term := Fusion2Product(category, obj.id, obj.id);
    check(Length(term) = 1 and term[1].multiplicity = 1,
        "square of a singleton label has one simple summand");
    term := Fusion2Product(category, term[1].id, obj.id);
    check(Length(term) = 1 and term[1].multiplicity = 1,
        "cube of a singleton label has one simple summand");
    obj := category.simples[term[1].id];
    check(obj.grade in H and rank(obj) = 9,
        "cube is a neutral full-stabilizer label");
    value := obj.cochain[Position(obj.pairs, [v,u])]
        - obj.cochain[Position(obj.pairs, [u,v])];
    check(IsInt(value - 1/3), "cube has the positive order-three commutator");

    Print("All fusion2-gap regression tests passed.\n");
end)();

QUIT_GAP(0);





