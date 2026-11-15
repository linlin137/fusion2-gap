# Run from the project root with: gap -q -b examples/s3.g
Read("init.g");

(function()
    local G, H, category;
    G := SymmetricGroup(3);
    H := Subgroup(G, [(1,2)]);
    category := Fusion2Category(G, H);
    Print("The untwisted example with G=S3 and H=C2\n");
    Fusion2PrintTable(category);
end)();

QUIT_GAP(0);
