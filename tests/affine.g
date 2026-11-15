# Run from the project root with: gap -q -b -T tests/affine.g
# This fixture enumerates a group of order 16, so it takes longer than testall.g.
Read("init.g");

(function()
    local u, v, w, x, G, H, L, coord, pi, category, matches, neutral;
    u := (1,2);
    v := (3,4);
    w := (5,6);
    x := (7,8);
    G := Group(u, v, w, x);
    H := Subgroup(G, [u,v,w]);
    L := Subgroup(H, [u,v]);
    coord := function(g, i)
        if i ^ g = i then
            return 0;
        fi;
        return 1;
    end;
    pi := Fusion2Inhomogeneous(args ->
        coord(args[1],7) * coord(args[2],5) *
        coord(args[3],1) * coord(args[4],3) / 2);
    category := Fusion2Category(G, H, pi : checkCocycle := false);

    # In the odd component the edge twist restricts trivially to L.
    # Although H^2(L,C^*) has two classes, changing the base point by w
    # adds the sign of u cup v, so these labels lie in one affine orbit.
    matches := Filtered(category.simples, obj ->
        not obj.grade in H and obj.stabilizer = L);
    neutral := Filtered(category.simples, obj ->
        obj.grade in H and obj.stabilizer = L);
    if Length(neutral) <> 2 then
        Print("FAIL: expected two neutral labels on <u,v>\n");
        QUIT_GAP(1);
    fi;
    if Length(matches) <> 1 then
        Print("FAIL: affine normalizer must identify the two labels on <u,v>\n");
        QUIT_GAP(1);
    fi;
    Print("Affine normalizer regression passed.\n");
end)();

QUIT_GAP(0);

