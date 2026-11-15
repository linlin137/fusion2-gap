# Run from the project root with: gap -q -b -T tests/recognition.g
Read("init.g");

(function()
    local check, model, verify2Group, smallNonzero, coord, phase, a, b, x,
          G, H, A, B, diag, pi, result, d, group, rotation, reflection,
          nontrivialAction, image, rotations, powers, exponentOf, reflectionBit, all, digit;

    check := function(ok, message)
        if not ok then
            Print("FAIL: ", message, "\n");
            QUIT_GAP(1);
        fi;
    end;

    # Both the action and the Postnikov cocycle are tested using ordinary
    # inhomogeneous order (q,r,s) in the returned two-group model.
    verify2Group := function(data)
        local P, M, q, r, s, t, f;
        P := data.pi1;
        M := data.pi2;
        f := data.postnikov;
        check(IsAbelian(M), "pi2 must be abelian");
        for q in Elements(P) do
            for r in Elements(P) do
                for t in Elements(M) do
                    check(data.action(q, data.action(r, t)) =
                        data.action(q*r, t), "action is a left action");
                od;
                for s in Elements(P) do
                    if One(P) in [q,r,s] then
                        check(f(q,r,s) = One(M), "normalized Postnikov cocycle");
                    fi;
                    for t in Elements(P) do
                        check(data.action(q, f(r,s,t)) * f(q*r,s,t)^-1 *
                            f(q,r*s,t) * f(q,r,s*t)^-1 * f(q,r,s) = One(M),
                            "twisted cocycle identity for the Postnikov class");
                    od;
                od;
            od;
        od;
    end;

    model := function(group, gauged, kind, p, m)
        local data;
        check(kind.status = "yes", "expected a recognized model");
        data := kind.data;
        check(Size(data.pi1) = p and Size(data.pi2) = m,
            "unexpected homotopy groups");
        verify2Group(data);
        if IsBound(data.normalComplement) then
            check(IsNormal(group, data.normalComplement) and
                IsAbelian(data.normalComplement) and
                Size(Intersection(data.normalComplement, gauged)) = 1 and
                Size(data.normalComplement) * Size(gauged) = Size(group),
                "2Rep must give an abelian normal complement");
        fi;
        return data;
    end;

    smallNonzero := function(data)
        local q;
        q := First(Elements(data.pi1), q -> q <> One(data.pi1));
        check(data.postnikov(q,q,q) <> One(data.pi2),
            "expected the nontrivial Z2 Postnikov class");
    end;

    coord := function(g, p)
        if p ^ g = p then
            return 0;
        fi;
        return 1;
    end;

    phase := function(g, value)
        return function(tuple)
            if tuple = [g,g,g] then
                return value;
            fi;
            return 0;
        end;
    end;

    # The b*a^3 anomaly across the three subgroups of C2 x C2 from Table 4
    # of arXiv:2608.08766. In particular both diagonal inputs require a
    # nonzero trivializing cochain, with fourth roots of unity as its values.
    a := (1,2);
    b := (3,4);
    G := Group(a,b);
    A := Subgroup(G,[a]);
    B := Subgroup(G,[b]);
    diag := Subgroup(G,[a*b]);
    pi := Fusion2Inhomogeneous(t -> coord(t[1],3) * coord(t[2],1) *
        coord(t[3],1) * coord(t[4],1) / 2);

    H := TrivialSubgroup(G);
    result := Fusion2Recognize(G,H,pi);
    d := model(G,H,result.vec,4,1);
    check(d.twist([b,a,a,a]) = 1/2, "recover the ordinary-group twist");
    check(result.rep.status = "no",
        "a nonzero ordinary-group anomaly excludes finite 2Rep");

    result := Fusion2Recognize(G,B,pi);
    d := model(G,B,result.vec,2,2);
    smallNonzero(d);
    check(result.rep.status = "no",
        "b*a^3 on the b-axis has no finite 2Rep model");

    result := Fusion2Recognize(Fusion2Category(G,A,pi,phase(a,1/2)));
    d := model(G,A,result.rep,2,2);
    smallNonzero(d);
    check(result.vec.status = "no",
        "the a-axis has a component without invertible objects");

    for x in [1/4,3/4] do
        result := Fusion2Recognize(G,diag,pi,phase(a*b,x));
        d := model(G,diag,result.rep,2,2);
        smallNonzero(d);
        check(result.vec.status = "no",
            "the diagonal has a component without invertible objects");
    od;

    # A (2,2) anomaly equal in cohomology to evaluating a nonzero
    # Postnikov class. The C4 -> C2 map of invertibles has no section.
    x := (5,6);
    G := Group(a,b,x);
    H := Subgroup(G,[a,b]);
    pi := Fusion2Inhomogeneous(t -> coord(t[1],5) * coord(t[2],5) *
        coord(t[3],1) * coord(t[4],3) / 2);
    result := Fusion2Recognize(G,H,pi);
    d := model(G,H,result.rep,4,2);
    check(result.vec.status = "no", "a nonsplit invertible-object extension");
    # The mod-two 3-cycle (a,a,b)+(a,b,a)+(b,a,a) detects a^2*b.
    check(d.postnikov(a,a,b) * d.postnikov(a,b,a) * d.postnikov(b,a,a)
        <> One(d.pi2), "detect the nontrivial mixed Postnikov class");

    # x*a^2*b on its own has a 2Rep model. The (3,1) addition x^3*a
    # prevents recognition by every complement while leaving object fusion
    # unchanged. This detects shortcuts that only inspect the fusion ring.
    pi := Fusion2Inhomogeneous(t ->
        (coord(t[1],5) * coord(t[2],1) * coord(t[3],1) * coord(t[4],3)
        + coord(t[1],5) * coord(t[2],5) * coord(t[3],5) * coord(t[4],1))/2);
    result := Fusion2Recognize(G,H,pi);
    check(result.vec.status = "no" and result.rep.status = "no",
        "a mixed anomaly with neither model");

    # Nontrivial conjugation actions for the two complementary gaugings of S3.
    G := SymmetricGroup(3);
    rotation := (1,2,3);
    reflection := (1,2);
    H := Subgroup(G,[reflection]);
    nontrivialAction := function(data)
        local q, a;
        q := First(Elements(data.pi1), q -> q <> One(data.pi1));
        a := First(Elements(data.pi2), a -> a <> One(data.pi2));
        check(data.action(q,a) = a^-1 and a <> a^-1,
            "the nontrivial C2 acts on C3 by inversion");
    end;
    result := Fusion2Recognize(G,H);
    d := model(G,H,result.rep,2,3);
    nontrivialAction(d);
    check(result.vec.status = "no", "the reflection subgroup is nonnormal");

    H := Subgroup(G,[rotation]);
    result := Fusion2Recognize(G,H);
    d := model(G,H,result.vec,2,3);
    nontrivialAction(d);
    check(result.rep.status = "no", "there is no normal order-two complement");

    # Anomaly b*beta with genuinely nontrivial coefficients. Writing each
    # element as s^epsilon*r^n, beta(s,s,s) evaluates on r as 1/4.
    rotation := (1,2,3,4);
    reflection := (2,4);
    G := Group(rotation,reflection);
    H := Subgroup(G,[reflection]);
    rotations := Subgroup(G,[rotation]);
    powers := List([0..3], i -> rotation^i);
    exponentOf := function(g)
        if g in rotations then
            return Position(powers,g)-1;
        fi;
        return Position(powers,reflection^-1*g)-1;
    end;
    reflectionBit := function(g)
        if g in rotations then
            return 0;
        fi;
        return 1;
    end;
    pi := Fusion2Inhomogeneous(t -> exponentOf(t[1])*reflectionBit(t[2])*
        reflectionBit(t[3])*reflectionBit(t[4])/4);
    result := Fusion2Recognize(G,H,pi);
    d := model(G,H,result.rep,2,4);
    image := d.postnikov(reflection,reflection,reflection);
    check(image <> One(d.pi2), "nontrivial Postnikov class for the D8 pairing");
    check(ForAny(Elements(d.pi2), a -> d.action(reflection,a) <> a),
        "D8 requires a nontrivial coefficient action");
    if d.normalComplement = rotations then
        check(Order(image) = 4, "the inversion-action Postnikov value is odd");
    fi;
    check(result.vec.status = "no", "the D8 reflection subgroup is nonnormal");

    # In a fixed C2^2 presentation the H^4 relative parameters have two
    # binary coordinates. The zero class is the only hit in both columns.
    a := (1,2);
    b := (3,4);
    G := Group(a,b);
    H := Subgroup(G,[a]);
    all := Fusion2RecognizeAll(G,H);
    check(Length(all) = 4 and Length(Set(List(all, c -> c.coordinates))) = 4,
        "there are four different relative twist classes for C2^2/C2");
    check(Number(all, c -> c.vec.status = "yes") = 2 and
        Number(all, c -> c.rep.status = "yes") = 3 and
        Number(all, c -> c.vec.status = "yes" and c.rep.status = "yes") = 1,
        "normal-form types for all four relative classes");

    # Evaluate the categorical associator extracted from the section itself
    # on an order-three bar cycle. Sign-only fixtures cannot detect reversal.
    a := (1,2,3);
    b := (4,5,6);
    G := Group(a,b);
    H := Subgroup(G,[b]);
    digit := function(g,p) return Position([p..p+2], p^g)-1; end;
    pi := Fusion2Inhomogeneous(t -> digit(t[1],4)*digit(t[2],1)*
        QuoInt(digit(t[3],1)+digit(t[4],1),3)/3);
    result := Fusion2Recognize(G,H,pi);
    d := model(G,H,result.vec,3,3);
    if IsBound(d.sectionWitness) then
        d := d.sectionWitness;
    fi;
    image := First(Elements(d.pi1), q -> digit(d.lift(q),1) = 1);
    check(FG2Mod1(Sum([0..2], i ->
        d.evaluate(d.postnikov(image,image^i,image),b), 0)) = 1/3,
        "section Postnikov calculation on a signed order-three cycle");

    # The classic twisted Vec example from Décoppet--Yu Example 4.3.3.
    group := Group((1,2,3,4));
    H := Subgroup(group,[(1,3)(2,4)]);
    result := Fusion2Recognize(group,H);
    d := model(group,H,result.vec,2,2);
    image := First(Elements(d.pi1), q -> q <> One(d.pi1));
    check(d.postnikov(image,image,image) = One(d.pi2),
        "the C4/C2 graded two-group has trivial Postnikov class");
    check(result.rep.status = "no", "C4 has no order-two complement");

    Print("Two-group recognition regressions passed.\n");
end)();

QUIT_GAP(0);




