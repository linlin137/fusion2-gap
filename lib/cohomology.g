# Normalized bar cochains with coefficients in the additive group Q/Z.
# All group tuples are chronological: two adjacent arrows g_i, g_(i+1)
# compose to g_(i+1)*g_i. The identity contributes zero to a cochain.

BindGlobal("FG2Mod1", function(value)
    if not IsRat(value) then
        Error("a phase must be an exact rational number modulo 1");
    fi;
    return (NumeratorRat(value) mod DenominatorRat(value))
        / DenominatorRat(value);
end);

BindGlobal("FG2BarData", function(group)
    local elements, identity, products, tuples;
    identity := One(group);
    elements := Filtered(Elements(group), g -> g <> identity);
    products := List(elements, g -> List(elements, h ->
        Position(elements, h*g)));
    tuples := [List(elements, g -> [g]), Tuples(elements, 2),
        Tuples(elements, 3)];
    return rec(
        group := group,
        identity := identity,
        elements := elements,
        products := products,
        tuples := tuples,
        pairs := tuples[2],
        triples := tuples[3]
    );
end);

BindGlobal("FG2BarTuples", function(data, degree)
    if degree = 0 then
        return [[]];
    fi;
    if not IsBound(data.tuples[degree]) then
        data.tuples[degree] := Tuples(data.elements, degree);
    fi;
    return data.tuples[degree];
end);

# Lexicographic index of a word in GAP's Tuples ordering.
BindGlobal("FG2WordIndex", function(size, word)
    local index, position;
    index := 0;
    for position in word do
        index := index * size + position - 1;
    od;
    return index + 1;
end);

BindGlobal("FG2BarValue", function(data, values, tuple)
    local word;
    if data.identity in tuple then
        return 0;
    fi;
    word := List(tuple, g -> Position(data.elements, g));
    return values[FG2WordIndex(Length(data.elements), word)];
end);

# A sparse row of the chain boundary, as [column, coefficient] terms.
# Repeated columns are permitted. The caller sums their coefficients.
BindGlobal("FG2BoundaryTerms", function(data, tuple)
    local word, degree, size, terms, face, product, j;
    word := List(tuple, g -> Position(data.elements, g));
    degree := Length(word);
    size := Length(data.elements);
    terms := [[FG2WordIndex(size, word{[2..degree]}), 1]];
    for j in [1..degree - 1] do
        product := data.products[word[j]][word[j+1]];
        if product <> fail then
            face := Concatenation(word{[1..j-1]}, [product],
                word{[j+2..degree]});
            Add(terms, [FG2WordIndex(size, face), (-1)^j]);
        fi;
    od;
    Add(terms, [FG2WordIndex(size, word{[1..degree-1]}), (-1)^degree]);
    return terms;
end);

BindGlobal("FG2Coboundary", function(data, degree, values)
    local target;
    if Length(values) <> Length(FG2BarTuples(data, degree)) then
        Error("cochain vector has the wrong length");
    fi;
    target := FG2BarTuples(data, degree+1);
    return List(target, tuple -> FG2Mod1(Sum(FG2BoundaryTerms(data, tuple),
        term -> term[2] * values[term[1]], 0)));
end);

# Compute an upper triangular basis of the augmented integer row lattice.
# The last coordinate is a numerator with a common denominator, so its
# zero-phase period keeps the consistency test integral.
BindGlobal("FG2Trivialize", function(data, degree, obstruction)
    local variables, equations, denominator, modulus, basis, width, row,
        phase, entry, divisor, pivot, gcd, replacement, multiple,
        i, j, k, term, solution;
    variables := Length(FG2BarTuples(data, degree));
    equations := FG2BarTuples(data, degree+1);
    if Length(equations) <> Length(obstruction) then
        Error("obstruction vector has the wrong length");
    fi;
    phase := List(obstruction, FG2Mod1);
    if ForAll(phase, value -> value = 0) then
        return ListWithIdenticalEntries(variables, 0);
    fi;

    denominator := Lcm(List(phase, DenominatorRat));
    # If y=d x has denominator D, then D*x is a cocycle. Positive-degree
    # cohomology is killed by |group|; adjusting x by a coboundary using
    # roots in Q/Z yields a solution of denominator dividing D*|group|.
    # Including these equations also bounds the integer pivots.
    modulus := denominator * Size(data.group);
    width := variables+1;
    basis := IdentityMat(width) * modulus;
    basis[width][width] := denominator;

    for i in [1..Length(equations)] do
        row := ListWithIdenticalEntries(width, 0);
        for term in FG2BoundaryTerms(data, equations[i]) do
            row[term[1]] := row[term[1]] + term[2];
        od;
        row[width] := phase[i] * denominator;
        for j in [1..variables] do
            entry := row[j];
            if entry = 0 then
                continue;
            fi;
            pivot := basis[j];
            divisor := pivot[j];
            if entry mod divisor = 0 then
                AddRowVector(row, pivot, -entry/divisor, j, width);
            else
                gcd := Gcdex(divisor, entry);
                replacement := gcd.coeff1 * pivot + gcd.coeff2 * row;
                # Paired with the replacement above, this is a
                # unimodular operation on the old pivot and current row.
                row := (divisor/gcd.gcd) * row;
                AddRowVector(row, pivot, -entry/gcd.gcd, j, width);

                # Reduce the new pivot's tail before reusing it. The
                # unchanged trailing basis rows are valid lattice rows.
                for k in [j+1..width] do
                    divisor := basis[k][k];
                    entry := replacement[k];
                    multiple := (entry - (entry mod divisor)) / divisor;
                    if multiple <> 0 then
                        AddRowVector(replacement, basis[k], -multiple, k, width);
                    fi;
                od;
                basis[j] := replacement;
            fi;
        od;
        if row[width] mod denominator <> 0 then
            return fail;
        fi;
    od;

    solution := ListWithIdenticalEntries(variables, 0);
    for j in [variables,variables-1..1] do
        pivot := basis[j];
        solution[j] := FG2Mod1((pivot[width] / denominator
            - pivot{[1..variables]} * solution) / pivot[j]);
    od;
    return solution;
end);

BindGlobal("FG2Trivialize3", function(data, obstruction)
    return FG2Trivialize(data, 2, obstruction);
end);

BindGlobal("FG2Trivialize4", function(data, obstruction)
    return FG2Trivialize(data, 3, obstruction);
end);

# Compute a split lattice basis for C_2 with the cycle lattice in the
# trailing coordinates. The second Smith form presents H_2 as the quotient
# of this cycle lattice by the integral boundaries. Q/Z is injective, so
# evaluating on H_2 gives the whole H^2, including all coboundary tests.
BindGlobal("FG2H2Data", function(data)
    local size, first, second, d2, d3, basis, change, cycleIndices,
        cycles, cycleColumns, moduli, torsion, cycleGenerators, j, row, term;

    if IsBound(data.h2) then
        return data.h2;
    fi;
    size := Length(data.elements);
    if size = 0 then
        data.h2 := rec(moduli := [], keyRows := []);
        return data.h2;
    fi;

    d2 := [];
    for row in data.pairs do
        change := ListWithIdenticalEntries(size, 0);
        for term in FG2BoundaryTerms(data, row) do
            change[term[1]] := change[term[1]] + term[2];
        od;
        Add(d2, change);
    od;
    first := SmithNormalFormIntegerMatTransforms(d2);
    basis := first.rowtrans;
    cycleIndices := [first.rank+1..Length(basis)];
    if Length(cycleIndices) = 0 then
        data.h2 := rec(moduli := [], keyRows := []);
        return data.h2;
    fi;
    cycles := basis{cycleIndices};
    change := basis^-1;
    cycleColumns := TransposedMat(change){cycleIndices};

    d3 := List(data.triples, function(tuple)
        local terms;
        terms := FG2BoundaryTerms(data, tuple);
        return List(cycleColumns,
            col -> Sum(terms, term -> term[2] * col[term[1]], 0));
    end);
    second := SmithNormalFormIntegerMatTransforms(BaseIntMat(d3));
    if second.rank <> Length(cycles) then
        Error("unexpected free summand in the second homology of a finite group");
    fi;
    moduli := List([1..second.rank], j -> AbsInt(second.normal[j][j]));
    torsion := Filtered([1..Length(moduli)], j -> moduli[j] > 1);
    if Length(torsion) = 0 then
        data.h2 := rec(moduli := [], keyRows := []);
        return data.h2;
    fi;

    cycleGenerators := second.coltrans^-1 * cycles;
    # A vector e_j/d_j in Smith coordinates extends by zero on the chosen
    # C_2 complement. Store the corresponding single cyclic generators.
    data.h2 := rec(
        moduli := moduli{torsion},
        keyRows := cycleGenerators{torsion},
        cochains := []
    );
    for j in torsion do
        row := Concatenation(ListWithIdenticalEntries(first.rank, 0),
            TransposedMat(second.coltrans)[j]);
        Add(data.h2.cochains,
            List(row * TransposedMat(change), value -> FG2Mod1(value / moduli[j])));
    od;
    return data.h2;
end);

BindGlobal("FG2H2Key", function(data, closed2)
    local form;
    if Length(closed2) <> Length(data.pairs) then
        Error("2-cochain vector has the wrong length");
    fi;
    form := FG2H2Data(data);
    return List(form.keyRows, row -> FG2Mod1(row * closed2));
end);

BindGlobal("FG2H2Representatives", function(data)
    local form, tuples, zero;
    form := FG2H2Data(data);
    zero := ListWithIdenticalEntries(Length(data.pairs), 0);
    if Length(form.moduli) = 0 then
        return [zero];
    fi;
    tuples := Cartesian(List(form.moduli, modulus -> [0..modulus-1]));
    return List(tuples, function(exponents)
        local phase, j;
        phase := zero;
        for j in [1..Length(exponents)] do
            phase := phase + exponents[j] * form.cochains[j];
        od;
        return List(phase, FG2Mod1);
    end);
end);



