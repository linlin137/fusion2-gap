# Solve sparse linear equations over Q/Z with a prescribed finite period
# for each variable. An equation row is a list of [column, coefficient]
# pairs, so multiple contributions to a column may be supplied separately.
BindGlobal("FG2SolvePhaseRows", function(variableCount, rhsList, termsAtIndex,
                                       variablePeriods)
    local phase, denominator, width, basis, row, term, entry, pivot,
          divisor, gcd, replacement, multiple, solution, i, j, k;

    if not IsInt(variableCount) or variableCount < 0
       or Length(variablePeriods) <> variableCount
       or not ForAll(variablePeriods, p -> IsInt(p) and p > 0) then
        Error("expected a positive integral period for each phase variable");
    fi;
    phase := List(rhsList, FG2Mod1);
    if ForAll(phase, value -> value = 0) then
        return ListWithIdenticalEntries(variableCount, 0);
    fi;
    if variableCount = 0 then
        return fail;
    fi;

    # Attach a numerator in the last coordinate. Each row then represents
    # an equation on [solution, -1/denominator] with target zero modulo 1.
    denominator := Lcm(List(phase, DenominatorRat));
    width := variableCount + 1;
    basis := List([1..width], j -> ListWithIdenticalEntries(width, 0));
    for j in [1..variableCount] do
        basis[j][j] := variablePeriods[j];
    od;
    basis[width][width] := denominator;

    for i in [1..Length(phase)] do
        row := ListWithIdenticalEntries(width, 0);
        for term in termsAtIndex(i) do
            row[term[1]] := row[term[1]] + term[2];
        od;
        row[width] := phase[i] * denominator;
        for j in [1..variableCount] do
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
                # Together these are a unimodular change of the two rows.
                row := (divisor/gcd.gcd) * row;
                AddRowVector(row, pivot, -entry/gcd.gcd, j, width);

                # Trim the new pivot using the still unchanged later rows of
                # the same lattice. This keeps intermediate integers small.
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
        # A nonzero phase on a zero coefficient row is a contradiction.
        if row[width] mod denominator <> 0 then
            return fail;
        fi;
    od;

    # Division takes a root in Q/Z. Initial period rows are in the lattice,
    # so any solution of the final triangular equations obeys those periods.
    solution := ListWithIdenticalEntries(variableCount, 0);
    for j in [variableCount,variableCount-1..1] do
        pivot := basis[j];
        solution[j] := FG2Mod1((pivot[width] / denominator
            - pivot{[1..variableCount]} * solution) / pivot[j]);
    od;
    return solution;
end);

# Read degreewise indices in the normalized relative chain complex. Index
# zero is reserved for an absolute simplex already in the subgroup complex.
BindGlobal("FG2RelativeBarIndices", function(data, subgroup, degree)
    local tuples, indices, position, relative;
    tuples := FG2BarTuples(data, degree);
    indices := ListWithIdenticalEntries(Length(tuples), 0);
    relative := [];
    for position in [1..Length(tuples)] do
        if not ForAll(tuples[position], g -> g in subgroup) then
            Add(relative, tuples[position]);
            indices[position] := Length(relative);
        fi;
    od;
    return rec(tuples := relative, indices := indices);
end);

# Enumerate H^4(BG,BH;Q/Z) as normalized cochains of G vanishing on H.
# These are gauge classes for the inclusion H <= G, before any identifications
# by group automorphisms. The two Smith calculations use dense bar matrices.
BindGlobal("FG2RelativeH4Representatives", function(group, subgroup)
    local data, degree3, degree4, boundary4, first, basis, change,
          cycleIndices, cycleColumns, boundaries, tuple, terms, term, row,
          second, orders, torsion, generators, j;

    if not IsGroup(group) or not IsFinite(group)
       or not IsGroup(subgroup) or not IsSubgroup(group, subgroup) then
        Error("expected a finite group and one of its subgroups");
    fi;
    if group = subgroup then
        return [rec(pi := tuple -> 0, coordinates := [], orders := [])];
    fi;
    data := FG2BarData(group);
    degree3 := FG2RelativeBarIndices(data, subgroup, 3);
    degree4 := FG2RelativeBarIndices(data, subgroup, 4);
    boundary4 := List(degree4.tuples, function(tuple)
        local row, term, column;
        row := ListWithIdenticalEntries(Length(degree3.tuples), 0);
        for term in FG2BoundaryTerms(data, tuple) do
            column := degree3.indices[term[1]];
            if column <> 0 then
                row[column] := row[column] + term[2];
            fi;
        od;
        return row;
    end);
    first := SmithNormalFormIntegerMatTransforms(boundary4);
    basis := first.rowtrans;
    cycleIndices := [first.rank+1..Length(basis)];
    if IsEmpty(cycleIndices) then
        return [rec(pi := tuple -> 0, coordinates := [], orders := [])];
    fi;
    change := TransposedMat(basis^-1);
    cycleColumns := change{cycleIndices};

    # Express integral boundaries in the cycle lattice from the first Smith
    # form. Iterating over 5-tuples avoids a separate list of all 5-simplices.
    boundaries := [];
    for tuple in IteratorOfTuples(data.elements, 5) do
        if not ForAll(tuple, g -> g in subgroup) then
            terms := [];
            for term in FG2BoundaryTerms(data, tuple) do
                j := degree4.indices[term[1]];
                if j <> 0 then
                    Add(terms, [j, term[2]]);
                fi;
            od;
            row := List(cycleColumns,
                column -> Sum(terms, term -> term[2] * column[term[1]], 0));
            if not ForAll(row, c -> c = 0) then
                Add(boundaries, row);
            fi;
        fi;
    od;
    second := SmithNormalFormIntegerMatTransforms(BaseIntMat(boundaries));
    if second.rank <> Length(cycleIndices) then
        Error("unexpected free part in H_4(BG,BH;Z) for a finite group");
    fi;
    orders := List([1..second.rank], j -> AbsInt(second.normal[j][j]));
    torsion := Filtered([1..Length(orders)], j -> orders[j] > 1);
    if IsEmpty(torsion) then
        return [rec(pi := tuple -> 0, coordinates := [], orders := [])];
    fi;

    # A coordinate 1/order_j on the Smith generator determines a Q/Z
    # cocycle. Extend by zero from the integral cycles' chosen complement.
    generators := List(torsion, function(j)
        local column, phase;
        column := List(second.coltrans, row -> row[j]);
        phase := Concatenation(ListWithIdenticalEntries(first.rank, 0),
                               column) * change;
        return List(phase, value -> FG2Mod1(value/orders[j]));
    end);
    orders := orders{torsion};
    return List(Cartesian(List(orders, order -> [0..order-1])), function(exponents)
        local values, j;
        values := ListWithIdenticalEntries(Length(degree4.tuples), 0);
        for j in [1..Length(generators)] do
            values := values + exponents[j] * generators[j];
        od;
        values := List(values, FG2Mod1);
        return rec(
            pi := function(tuple)
                local index, column;
                if data.identity in tuple then
                    return 0;
                fi;
                index := FG2WordIndex(Length(data.elements),
                                     List(tuple, g -> Position(data.elements, g)));
                column := degree4.indices[index];
                if column = 0 then
                    return 0;
                fi;
                return values[column];
            end,
            coordinates := exponents,
            orders := orders
        );
    end);
end);
