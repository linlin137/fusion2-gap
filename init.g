# Load from the project root.
if not IsBoundGlobal("Fusion2Category") then
    Read("lib/cohomology.g");
    Read("lib/fusion.g");
fi;

if not IsBoundGlobal("Fusion2Recognize") then
    Read("lib/recognition-linear.g");
    Read("lib/recognition.g");
    Read("lib/recognition-vec.g");
fi;
