# Run from the project root with: gap -q -b examples/c2-cubed.g
Read("init.g");

(function()
    local u, v, x, G, coord, signCups, cases, entry, category;

    # Independent order-two coordinates as disjoint transpositions.
    u := (1,2);
    v := (3,4);
    x := (5,6);
    G := Group(u, v, x);
    coord := function(g, point)
        if point ^ g = point then
            return 0;
        fi;
        return 1;
    end;

    # A word [5,5,1,3] encodes x cup x cup u cup v. Add words to
    # encode a sum of mod-two cup products. A sign is a phase in Q/Z.
    signCups := function(words)
        return Fusion2Inhomogeneous(args ->
            Sum(words, word -> Product([1..4],
                i -> coord(args[i], word[i]))) / 2);
    end;

    cases := [
        rec(title := "H=<u>, pi=(-1)^(x u^3)",
            H := Subgroup(G, [u]), pi := signCups([[5,1,1,1]])),
        rec(title := "H=<u,v>, pi=(-1)^(x^2 u v)",
            H := Subgroup(G, [u,v]), pi := signCups([[5,5,1,3]])),
        rec(title := "H=<u,v>, pi=(-1)^(x u^2 v)",
            H := Subgroup(G, [u,v]), pi := signCups([[5,1,1,3]])),
        rec(title := "H=<u,v>, pi=(-1)^(x (u^3 + u^2 v + v^3))",
            H := Subgroup(G, [u,v]),
            pi := signCups([[5,1,1,1],[5,1,1,3],[5,3,3,3]]))
    ];
    for entry in cases do
        Print("\n", entry.title, "\n");
        category := Fusion2Category(G, entry.H, entry.pi);
        Fusion2PrintTable(category);
    od;
end)();

QUIT_GAP(0);
