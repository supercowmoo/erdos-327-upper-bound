module

public import D327.Extend
public import D327.RowSyntax
public import D327.FractionRows
public import D327.LargerRows

@[expose] public section

namespace Strong327.Block1
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option shiftLeft.threshold 2000001
private def row101_69C : Row.Cert := cliques% "69,32;68,33;67,34;65,36;64,37;62,39;61,40;59,42;21,28;4,12;14,35;58,43;57,44;53,48;24,8;56,45;9,18;63,38;5,20;52,49;51,50;47,54;46,55;41,60;22,66;2,6;3,15;30,10"
theorem row101_69 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 101 27 [69] := by
  apply Row.certified row101_69C ha
  decide +kernel
private def row101_70C : Row.Cert := cliques% "69,32;68,33;67,34;65,36;64,37;62,39;61,40;59,42;21,28;4,12;14,35;58,43;57,44;53,48;24,8;56,45;9,18;63,38;5,20;52,49;51,50;47,54;46,55;41,60;31,70;22,66;2,6;3,15;30,10"
theorem row101_70 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 101 28 [70] := by
  apply Row.certified row101_70C ha
  decide +kernel
private def row101_72C : Row.Cert := cliques% "71,30;69,32;68,33;67,34;65,36;64,37;62,39;61,40;10,15;3,6;59,42;21,28;70,31;4,12;14,35;58,43;57,44;53,48;52,49;51,50;47,54;46,55;66,22;41,60;20,5;38,63;18,9;45,56;8,24;72,29"
theorem row101_72 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 101 29 [72] := by
  apply Row.certified row101_72C ha
  decide +kernel
private def row101_74C : Row.Cert := cliques% "74,27;71,30;69,32;68,33;67,34;65,36;64,37;62,39;61,40;10,15;3,6;59,42;21,28;70,31;4,12;14,35;58,43;57,44;53,48;52,49;51,50;75,26;47,54;46,55;66,22;41,60;20,5;38,63;18,9;45,56;8,24;72,29"
theorem row101_74 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 101 30 [74, 75] := by
  apply Row.certified row101_74C ha
  decide +kernel
private def row101_76C : Row.Cert := cliques% "76,25;74,27;71,30;69,32;68,33;67,34;65,36;64,37;62,39;61,40;10,15;3,6;59,42;14,35;58,43;57,44;53,48;52,49;51,50;75,26;47,54;46,55;66,22;41,60;38,63;18,9;31,70;29,72;56,8;45,5;20,12;24,77;21,28"
theorem row101_76 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 101 32 [77] := by
  apply Row.certified row101_76C ha
  decide +kernel
private def row101_78C : Row.Cert := cliques% "76,25;74,27;71,30;69,32;68,33;67,34;65,36;64,37;62,39;61,40;10,15;3,6;59,42;14,35;58,43;57,44;53,48;52,49;51,50;75,26;78,23;47,54;46,55;66,22;41,60;38,63;18,9;31,70;29,72;56,8;45,5;20,80;21,28;4,12;24,77"
theorem row101_78 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 101 33 [78, 80] := by
  apply Row.certified row101_78C ha
  decide +kernel
private def row101_80C : Row.Cert := cliques% "82,19;81,20;5,45;76,25;74,27;71,30;69,32;68,33;67,34;65,36;64,37;62,39;61,40;10,15;3,6;59,42;14,35;58,43;57,44;53,48;80,21;77,24;8,56;52,49;51,50;75,26;78,23;47,54;46,55;66,22;41,60;12,4;28,70;38,63;18,9;72,29"
theorem row101_80 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 101 35 [82] := by
  apply Row.certified row101_80C ha
  decide +kernel
private def row101_82C : Row.Cert := cliques% "85,16;82,19;81,20;5,45;76,25;74,27;71,30;69,32;68,33;67,34;65,36;64,37;62,39;61,40;10,15;3,6;59,42;58,43;57,44;53,48;80,21;77,24;8,56;52,49;51,50;75,26;78,23;47,54;46,55;41,60;38,63;18,9;72,29;31,70;22,66;35,14;17,84;28,4"
theorem row101_82 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 101 36 [84, 85] := by
  apply Row.certified row101_82C ha
  decide +kernel
private def row103_71C : Row.Cert := cliques% "71,32;69,34;68,35;14,42;21,28;4,12;67,36;65,38;64,39;62,41;59,44;58,45;9,18;63,40;5,20;57,46;53,50;52,51;49,54;47,56;8,24;43,60;37,66;55,48;33,70;2,6;3,15;30,10"
theorem row103_71 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 103 27 [71] := by
  apply Row.certified row103_71C ha
  decide +kernel
private def row103_72C : Row.Cert := cliques% "71,32;69,34;68,35;14,42;21,28;4,12;67,36;65,38;64,39;62,41;59,44;58,45;5,20;57,46;53,50;52,51;49,54;47,56;8,24;43,60;37,66;55,48;33,70;31,72;9,18;63,40;2,6;3,15;30,10"
theorem row103_72 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 103 28 [72] := by
  apply Row.certified row103_72C ha
  decide +kernel
private def row103_74C : Row.Cert := cliques% "74,29;71,32;69,34;68,35;14,42;21,28;4,12;67,36;65,38;64,39;62,41;59,44;58,45;5,20;57,46;53,50;75,15;3,6;52,51;49,54;47,56;8,24;43,60;37,66;55,48;33,70;30,10;40,63;18,9;72,31"
theorem row103_74 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 103 29 [75] := by
  apply Row.certified row103_74C ha
  decide +kernel
private def row103_76C : Row.Cert := cliques% "76,27;74,29;71,32;69,34;68,35;14,42;67,36;65,38;64,39;62,41;59,44;58,45;5,20;57,46;53,50;52,51;49,54;47,56;8,24;43,60;37,66;55,48;33,70;31,72;9,18;63,40;26,77;21,28;75,15;10,30;3,6;12,4"
theorem row103_76 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 103 30 [76, 77] := by
  apply Row.certified row103_76C ha
  decide +kernel
private def row103_78C : Row.Cert := cliques% "76,27;74,29;71,32;69,34;68,35;14,42;67,36;65,38;64,39;62,41;59,44;58,45;5,20;57,46;53,50;52,51;49,54;47,56;8,24;43,60;37,66;55,48;80,23;33,70;31,72;9,18;63,40;25,78;26,77;21,28;75,15;10,30;3,6;12,4"
theorem row103_78 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 103 32 [78, 80] := by
  apply Row.certified row103_78C ha
  decide +kernel
private def row103_80C : Row.Cert := cliques% "82,21;81,22;76,27;74,29;71,32;69,34;68,35;14,42;67,36;65,38;64,39;62,41;59,44;77,26;78,25;58,45;5,20;57,46;53,50;52,51;49,54;47,56;8,24;43,60;37,66;55,48;80,23;33,70;31,72;9,18;63,40;2,6;12,4;28,75;3,15;30,10"
theorem row103_80 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 103 34 [81, 82] := by
  apply Row.certified row103_80C ha
  decide +kernel
private def row103_82C : Row.Cert := cliques% "85,18;82,21;81,22;76,27;54,49;74,29;71,32;69,34;68,35;67,36;65,38;64,39;62,41;61,42;14,84;63,40;59,44;77,26;78,25;58,45;9,72;5,20;57,46;53,50;52,51;47,56;8,24;43,60;37,66;55,48;80,23;33,70;2,6;12,4;28,75;3,15;30,10"
theorem row103_82 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 103 36 [85] := by
  apply Row.certified row103_82C ha
  decide +kernel
private def row107_74C : Row.Cert := cliques% "74,33;71,36;69,38;68,39;67,40;65,42;21,28;4,12;14,35;64,43;62,45;5,20;61,46;59,48;58,49;57,50;53,54;52,55;51,56;8,24;72,9;47,60;44,63;18,6;3,15;75,32;10,30;70,37;41,66"
theorem row107_74 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 107 27 [74, 75] := by
  apply Row.certified row107_74C ha
  decide +kernel
private def row107_76C : Row.Cert := cliques% "76,31;74,33;71,36;69,38;68,39;67,40;65,42;14,35;64,43;62,45;5,20;61,46;59,48;58,49;57,50;53,54;52,55;51,56;8,24;72,9;47,60;41,66;37,70;32,75;2,6;18,63;44,77;21,28;4,12;3,15;30,10"
theorem row107_76 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 107 29 [76, 77] := by
  apply Row.certified row107_76C ha
  decide +kernel
private def row107_78C : Row.Cert := cliques% "76,31;74,33;71,36;69,38;68,39;67,40;65,42;14,35;64,43;62,45;5,20;61,46;59,48;80,27;58,49;57,50;53,54;52,55;51,56;8,24;72,9;47,60;41,66;37,70;32,75;29,78;2,6;18,63;44,77;21,28;4,12;3,15;30,10"
theorem row107_78 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 107 31 [78, 80] := by
  apply Row.certified row107_78C ha
  decide +kernel
private def row107_80C : Row.Cert := cliques% "82,25;81,26;76,31;74,33;71,36;69,38;68,39;78,29;67,40;65,42;14,35;64,43;62,45;5,20;61,46;59,48;80,27;58,49;57,50;53,54;52,55;51,56;8,24;72,9;47,60;41,66;37,70;32,75;2,6;18,63;44,77;21,28;4,12;3,15;30,10"
theorem row107_80 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 107 33 [81, 82] := by
  apply Row.certified row107_80C ha
  decide +kernel
private def row107_82C : Row.Cert := cliques% "85,22;82,25;81,26;76,31;74,33;71,36;69,38;68,39;78,29;67,40;65,42;64,43;62,45;5,20;61,46;59,48;80,27;58,49;57,50;53,54;52,55;51,56;8,24;47,60;41,66;37,70;32,75;23,84;14,35;72,9;2,6;18,63;44,77;21,28;4,12;3,15;30,10"
theorem row107_82 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 107 35 [84, 85] := by
  apply Row.certified row107_82C ha
  decide +kernel
private def row109_74C : Row.Cert := cliques% "74,35;14,42;21,28;4,12;71,38;69,40;68,41;65,44;64,45;5,20;62,47;61,48;59,50;58,51;57,52;53,56;8,24;49,60;46,63;43,66;55,54;39,70;37,72;36,18;34,75;2,6;3,15;30,10"
theorem row109_74 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 109 27 [75] := by
  apply Row.certified row109_74C ha
  decide +kernel
private def row109_76C : Row.Cert := cliques% "76,33;74,35;14,42;71,38;69,40;68,41;65,44;64,45;5,20;62,47;61,48;59,50;58,51;57,52;53,56;8,24;49,60;46,63;43,66;55,54;39,70;37,72;9,18;36,12;4,28;21,77;34,75;2,6;3,15;30,10"
theorem row109_76 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 109 28 [76, 77] := by
  apply Row.certified row109_76C ha
  decide +kernel
private def row109_78C : Row.Cert := cliques% "76,33;74,35;14,42;71,38;69,40;68,41;65,44;64,45;5,20;62,47;61,48;80,29;59,50;58,51;57,52;53,56;8,24;49,60;46,63;43,66;55,54;37,72;9,18;36,12;4,28;21,77;34,75;31,78;39,70;2,6;3,15;30,10"
theorem row109_78 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 109 30 [78, 80] := by
  apply Row.certified row109_78C ha
  decide +kernel
private def row109_80C : Row.Cert := cliques% "82,27;81,28;4,12;76,33;74,35;14,42;21,77;44,65;71,38;69,40;68,41;64,45;5,20;62,47;61,48;80,29;59,50;58,51;57,52;53,56;8,24;49,60;46,63;43,66;55,54;37,72;36,18;34,75;31,78;39,70;2,6;3,15;30,10"
theorem row109_80 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 109 32 [82] := by
  apply Row.certified row109_80C ha
  decide +kernel
private def row109_82C : Row.Cert := cliques% "85,24;8,56;82,27;81,28;4,12;76,33;74,35;71,38;69,40;68,41;67,42;21,77;44,65;14,84;64,45;5,20;62,47;61,48;80,29;59,50;58,51;57,52;49,60;46,63;43,66;55,54;37,72;36,18;34,75;31,78;39,70;2,6;3,15;30,10"
theorem row109_82 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 109 33 [85] := by
  apply Row.certified row109_82C ha
  decide +kernel
private def row109_84C : Row.Cert := cliques% "87,22;86,23;85,24;8,56;82,27;81,28;4,12;76,33;74,35;71,38;69,40;68,41;67,42;21,77;44,65;14,84;64,45;5,20;62,47;61,48;80,29;59,50;58,51;57,52;49,60;46,63;43,66;55,54;37,72;36,18;34,75;31,78;39,70;2,6;3,15;30,10"
theorem row109_84 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 109 34 [86, 87] := by
  apply Row.certified row109_84C ha
  decide +kernel
private def row109_86C : Row.Cert := cliques% "87,22;86,23;85,24;8,56;82,27;81,28;4,12;76,33;74,35;71,38;69,40;88,21;68,41;67,42;14,84;65,44;77,32;64,45;5,20;62,47;61,48;80,29;59,50;58,51;57,52;49,60;46,63;43,66;55,54;37,72;36,18;34,75;31,78;39,70;19,90;2,6;3,15;30,10"
theorem row109_86 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 109 36 [88, 90] := by
  apply Row.certified row109_86C ha
  decide +kernel
private def row113_76C : Row.Cert := cliques% "76,37;74,39;71,42;14,35;69,44;68,45;5,20;67,46;65,48;64,49;62,51;61,52;59,54;58,55;57,56;8,24;53,60;40,10;47,66;43,70;41,72;9,18;63,50;38,75;2,6;30,15;12,4;28,21;77,36"
theorem row113_76 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 113 27 [76, 77] := by
  apply Row.certified row113_76C ha
  decide +kernel
private def row113_78C : Row.Cert := cliques% "76,37;74,39;71,42;14,35;78,26;69,44;68,45;5,20;67,46;65,48;80,33;64,49;62,51;61,52;59,54;58,55;57,56;8,24;53,60;40,10;47,66;43,70;41,72;9,18;63,50;38,75;2,6;30,15;12,4;28,21;77,36"
theorem row113_78 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 113 29 [78, 80] := by
  apply Row.certified row113_78C ha
  decide +kernel
private def row113_80C : Row.Cert := cliques% "82,31;81,32;76,37;74,39;71,42;14,35;78,26;69,44;68,45;5,20;67,46;65,48;80,33;64,49;62,51;61,52;59,54;58,55;57,56;8,24;53,60;40,10;47,66;43,70;41,72;9,18;63,50;38,75;2,6;30,15;12,4;28,21;77,36"
theorem row113_80 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 113 31 [81, 82] := by
  apply Row.certified row113_80C ha
  decide +kernel
private def row113_82C : Row.Cert := cliques% "85,28;4,12;82,31;81,32;76,37;74,39;71,42;21,77;44,69;68,45;5,20;67,46;65,48;80,33;64,49;62,51;61,52;59,54;58,55;57,56;8,24;53,60;40,10;47,66;43,70;41,72;36,18;38,75;50,63;29,84;14,35;78,26;2,6;30,15"
theorem row113_82 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 113 33 [85] := by
  apply Row.certified row113_82C ha
  decide +kernel
private def row113_84C : Row.Cert := cliques% "87,26;86,27;85,28;4,12;82,31;81,32;76,37;74,39;78,35;71,42;21,77;44,69;14,84;68,45;5,20;67,46;65,48;80,33;64,49;62,51;61,52;59,54;58,55;57,56;8,24;53,60;40,10;47,66;43,70;41,72;36,18;63,50;38,75;2,6;30,15"
theorem row113_84 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 113 34 [87] := by
  apply Row.certified row113_84C ha
  decide +kernel
private def row113_86C : Row.Cert := cliques% "87,26;86,27;85,28;4,12;82,31;81,32;76,37;74,39;78,35;71,42;21,77;44,69;14,84;68,45;5,20;67,46;65,48;80,33;64,49;62,51;61,52;59,54;58,55;57,56;8,24;53,60;47,66;43,70;41,72;36,18;63,50;38,75;25,88;40,10;23,90;2,6;30,15"
theorem row113_86 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 113 35 [88, 90] := by
  apply Row.certified row113_86C ha
  decide +kernel
private def row127_78C : Row.Cert := cliques% "76,51;74,53;71,56;8,24;69,58;68,59;67,60;40,10;65,62;64,63;61,66;55,72;57,70;52,75;50,77;49,78;47,80;48,16;27,54;7,42;21,28;4,12;14,35;2,6;3,15;30,20;5,45;36,18"
theorem row127_78 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 127 27 [80] := by
  apply Row.certified row127_78C ha
  decide +kernel
private def row127_80C : Row.Cert := cliques% "82,45;5,20;81,46;76,51;74,53;71,56;8,24;69,58;68,59;67,60;40,10;65,62;64,63;61,66;55,72;9,18;54,27;36,12;4,28;57,70;52,75;50,77;21,42;14,35;49,78;47,80;48,16;2,6;30,15"
theorem row127_80 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 127 28 [82] := by
  apply Row.certified row127_80C ha
  decide +kernel
private def row127_82C : Row.Cert := cliques% "85,42;82,45;5,20;81,46;76,51;74,53;71,56;8,24;69,58;68,59;67,60;40,10;65,62;64,63;61,66;55,72;9,18;54,27;36,12;4,28;21,77;50,75;57,70;49,78;47,80;48,16;43,84;14,35;2,6;30,15"
theorem row127_82 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 127 29 [85] := by
  apply Row.certified row127_82C ha
  decide +kernel
private def row127_84C : Row.Cert := cliques% "87,40;86,41;85,42;82,45;5,20;81,46;76,51;74,53;71,56;8,24;69,58;68,59;67,60;65,62;64,63;61,66;55,72;9,18;54,27;36,12;4,28;21,77;50,75;57,70;49,78;47,80;48,16;43,84;14,35;2,6;3,15;30,10"
theorem row127_84 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 127 30 [86, 87] := by
  apply Row.certified row127_84C ha
  decide +kernel
private def row127_86C : Row.Cert := cliques% "87,40;86,41;85,42;82,45;5,20;81,46;76,51;74,53;71,56;8,24;69,58;68,59;67,60;65,62;64,63;61,66;55,72;9,18;54,27;36,12;4,28;21,77;50,75;33,88;39,78;57,70;47,80;48,16;43,84;14,35;37,90;2,6;3,15;30,10"
theorem row127_86 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 127 32 [88, 90] := by
  apply Row.certified row127_86C ha
  decide +kernel
private def row127_88C : Row.Cert := cliques% "92,35;87,40;86,41;85,42;14,84;7,91;82,45;5,20;81,46;76,51;74,53;71,56;8,24;69,58;68,59;67,60;65,62;64,63;61,66;55,72;9,18;54,27;36,12;4,28;21,77;50,75;33,88;39,78;57,70;47,80;48,16;37,90;2,6;3,15;30,10"
theorem row127_88 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 127 34 [92] := by
  apply Row.certified row127_88C ha
  decide +kernel
private def row127_90C : Row.Cert := cliques% "94,33;93,34;92,35;87,40;88,39;86,41;85,42;14,84;7,91;82,45;5,20;81,46;76,51;74,53;71,56;8,24;69,58;68,59;67,60;65,62;64,63;61,66;55,72;9,18;54,27;36,12;4,28;21,77;50,75;57,70;49,78;47,80;48,16;37,90;2,6;3,15;30,10"
theorem row127_90 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 127 35 [93, 94] := by
  apply Row.certified row127_90C ha
  decide +kernel
private def row131_80C : Row.Cert := cliques% "82,49;81,50;76,55;74,57;71,60;69,62;68,63;67,64;65,66;61,70;59,72;53,78;51,80;44,77;27,54;16,48;7,42;21,28;4,12;14,35;2,6;3,15;75,56;8,24;40,10;30,20;5,45;36,18"
theorem row131_80 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 131 27 [82] := by
  apply Row.certified row131_80C ha
  decide +kernel
private def row131_82C : Row.Cert := cliques% "85,46;82,49;81,50;76,55;74,57;71,60;69,62;68,63;67,64;65,66;61,70;59,72;53,78;51,80;47,84;44,77;27,54;16,48;7,42;21,28;4,12;14,35;2,6;3,15;75,56;8,24;40,10;30,20;5,45;36,18"
theorem row131_82 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 131 28 [84, 85] := by
  apply Row.certified row131_82C ha
  decide +kernel
private def row131_84C : Row.Cert := cliques% "87,44;86,45;5,20;85,46;82,49;81,50;76,55;74,57;71,60;69,62;68,63;67,64;65,66;61,70;59,72;9,18;36,12;4,28;53,78;51,80;47,84;27,54;77,21;16,48;7,42;14,35;2,6;3,15;75,56;8,24;40,10"
theorem row131_84 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 131 30 [87] := by
  apply Row.certified row131_84C ha
  decide +kernel
private def row131_86C : Row.Cert := cliques% "87,44;86,45;5,20;85,46;82,49;81,50;76,55;74,57;71,60;69,62;68,63;67,64;65,66;33,88;61,70;59,72;9,18;36,12;4,28;53,78;51,80;47,84;41,90;27,54;77,21;16,48;7,42;14,35;2,6;3,15;75,56;8,24;40,10"
theorem row131_86 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 131 31 [88, 90] := by
  apply Row.certified row131_86C ha
  decide +kernel
private def row131_88C : Row.Cert := cliques% "92,39;87,44;86,45;5,20;85,46;82,49;81,50;76,55;74,57;71,60;69,62;68,63;67,64;65,66;33,88;61,70;59,72;9,18;36,12;4,28;53,78;51,80;47,84;41,90;27,54;77,21;16,48;2,6;3,15;75,56;8,24;35,14;42,7;91,40;10,30"
theorem row131_88 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 131 33 [91, 92] := by
  apply Row.certified row131_88C ha
  decide +kernel
private def row131_90C : Row.Cert := cliques% "94,37;93,38;92,39;87,44;86,45;5,20;85,46;82,49;81,50;76,55;74,57;71,60;69,62;68,63;67,64;65,66;33,88;61,70;59,72;9,18;36,12;4,28;53,78;51,80;47,84;41,90;27,54;77,21;16,48;2,6;3,15;75,56;8,24;35,14;42,7;91,40;10,30"
theorem row131_90 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 131 35 [93, 94] := by
  apply Row.certified row131_90C ha
  decide +kernel
private def row137_82C : Row.Cert := cliques% "85,52;82,55;81,56;8,24;76,61;74,63;71,66;69,68;67,70;65,72;62,75;59,78;57,80;48,16;53,84;44,77;27,54;7,42;21,28;4,12;14,35;2,6;3,15;10,40;18,9;36,45;5,20;60,30"
theorem row137_82 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 137 27 [85] := by
  apply Row.certified row137_82C ha
  decide +kernel
private def row137_84C : Row.Cert := cliques% "87,50;86,51;85,52;82,55;81,56;8,24;76,61;74,63;71,66;69,68;67,70;65,72;62,75;59,78;57,80;48,16;53,84;44,77;27,54;7,42;21,28;4,12;14,35;2,6;3,15;10,40;18,9;36,45;5,20;60,30"
theorem row137_84 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 137 28 [86, 87] := by
  apply Row.certified row137_84C ha
  decide +kernel
private def row137_86C : Row.Cert := cliques% "87,50;86,51;85,52;82,55;81,56;8,24;76,61;74,63;71,66;33,88;69,68;67,70;65,72;62,75;59,78;57,80;48,16;53,84;47,90;44,77;27,54;7,42;21,28;4,12;14,35;2,6;3,15;10,40;18,9;36,45;5,20;60,30"
theorem row137_86 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 137 30 [88, 90] := by
  apply Row.certified row137_86C ha
  decide +kernel
private def row137_88C : Row.Cert := cliques% "92,45;5,20;87,50;86,51;85,52;82,55;81,56;8,24;76,61;74,63;71,66;33,88;69,68;67,70;65,72;9,18;54,27;62,75;59,78;57,80;48,16;53,84;47,90;46,91;7,42;14,35;44,77;21,28;4,12;36,60;40,10;2,6;30,15"
theorem row137_88 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 137 32 [92] := by
  apply Row.certified row137_88C ha
  decide +kernel
private def row137_90C : Row.Cert := cliques% "94,43;93,44;92,45;5,20;87,50;86,51;85,52;82,55;81,56;8,24;76,61;74,63;71,66;33,88;69,68;67,70;65,72;9,18;54,27;62,75;59,78;57,80;48,16;53,84;47,90;46,91;7,42;14,35;2,6;3,15;30,10;40,60;77,21;28,4;12,36"
theorem row137_90 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 137 33 [93, 94] := by
  apply Row.certified row137_90C ha
  decide +kernel
private def row137_92C : Row.Cert := cliques% "95,42;7,91;94,43;93,44;92,45;5,20;87,50;86,51;85,52;82,55;81,56;8,24;76,61;74,63;71,66;33,88;69,68;67,70;65,72;9,18;54,27;62,75;59,78;57,80;53,84;14,35;47,90;41,96;48,16;2,6;3,15;30,10;40,60;77,21;28,4;12,36"
theorem row137_92 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 137 35 [96] := by
  apply Row.certified row137_92C ha
  decide +kernel
private def row137_94C : Row.Cert := cliques% "98,39;95,42;7,91;94,43;93,44;92,45;5,20;87,50;86,51;85,52;82,55;81,56;8,24;76,61;74,63;71,66;33,88;22,99;69,68;67,70;65,72;9,18;54,27;62,75;59,78;57,80;53,84;14,35;47,90;41,96;48,16;2,6;3,15;30,10;40,60;77,21;28,4;12,36"
theorem row137_94 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 137 36 [98, 99] := by
  apply Row.certified row137_94C ha
  decide +kernel
private def row139_84C : Row.Cert := cliques% "87,52;86,53;85,54;82,57;81,58;76,63;74,65;71,68;69,70;67,72;64,75;62,77;61,78;59,80;33,66;55,84;16,48;7,42;56,8;21,28;4,12;24,40;14,35;2,6;3,15;10,30;60,20;5,45;36,18"
theorem row139_84 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 139 27 [86, 87] := by
  apply Row.certified row139_84C ha
  decide +kernel
private def row139_86C : Row.Cert := cliques% "87,52;86,53;85,54;82,57;81,58;76,63;74,65;71,68;69,70;67,72;64,75;62,77;61,78;59,80;51,88;33,66;55,84;49,90;16,48;7,42;56,8;21,28;4,12;24,40;14,35;2,6;3,15;10,30;60,20;5,45;36,18"
theorem row139_86 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 139 29 [88, 90] := by
  apply Row.certified row139_86C ha
  decide +kernel
private def row139_88C : Row.Cert := cliques% "92,47;87,52;86,53;85,54;82,57;81,58;76,63;74,65;71,68;69,70;67,72;64,75;62,77;61,78;59,80;51,88;33,66;55,84;49,90;16,48;91,7;2,6;3,15;35,14;10,40;24,8;56,42;21,28;4,12;18,9;36,45;5,20;60,30"
theorem row139_88 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 139 31 [91, 92] := by
  apply Row.certified row139_88C ha
  decide +kernel
private def row139_90C : Row.Cert := cliques% "94,45;5,20;93,46;92,47;87,52;86,53;85,54;82,57;81,58;76,63;74,65;71,68;69,70;67,72;9,18;64,75;62,77;61,78;59,80;51,88;33,66;55,84;49,90;16,48;91,7;2,6;3,15;35,14;10,30;42,21;28,4;56,8;24,40;60,12,36"
theorem row139_90 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 139 33 [93, 94] := by
  apply Row.certified row139_90C ha
  decide +kernel
private def row139_92C : Row.Cert := cliques% "95,44;94,45;5,20;93,46;92,47;87,52;86,53;85,54;82,57;81,58;76,63;74,65;71,68;69,70;67,72;9,18;64,75;62,77;61,78;59,80;51,88;33,66;55,84;49,90;43,96;16,48;91,7;2,6;3,15;35,14;10,30;42,21;28,4;56,8;24,40;60,12,36"
theorem row139_92 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 139 35 [95, 96] := by
  apply Row.certified row139_92C ha
  decide +kernel
private def row149_86C : Row.Cert := cliques% "87,62;86,63;85,64;82,67;81,68;74,75;71,78;69,80;65,84;61,88;33,66;59,90;44,77;27,54;16,48;7,42;21,28;70,30;4,12;14,35;2,6;3,15;10,40;60,20;5,45;36,18;9,72;56,8"
theorem row149_86 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 149 27 [90] := by
  apply Row.certified row149_86C ha
  decide +kernel
private def row149_88C : Row.Cert := cliques% "92,57;87,62;86,63;85,64;82,67;81,68;74,75;71,78;69,80;65,84;61,88;33,66;59,90;58,91;7,42;14,35;44,77;21,28;70,30;4,12;27,54;16,48;2,6;3,15;10,40;60,20;5,45;36,18;9,72;56,8"
theorem row149_88 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 149 28 [91, 92] := by
  apply Row.certified row149_88C ha
  decide +kernel
private def row149_90C : Row.Cert := cliques% "94,55;93,56;8,24;92,57;87,62;86,63;85,64;82,67;81,68;74,75;71,78;69,80;48,16;65,84;61,88;33,66;59,90;58,91;7,42;14,35;44,77;21,28;70,30;4,12;27,54;2,6;3,15;10,40;60,20;5,45;36,18;9,72"
theorem row149_90 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 149 30 [93, 94] := by
  apply Row.certified row149_90C ha
  decide +kernel
private def row149_92C : Row.Cert := cliques% "95,54;94,55;93,56;8,24;92,57;87,62;86,63;85,64;82,67;81,68;74,75;71,78;69,80;65,84;61,88;33,66;59,90;58,91;7,42;14,35;53,96;48,16;44,77;21,28;70,30;4,12;2,6;3,15;10,40;60,20;5,45;36,18;9,72"
theorem row149_92 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 149 32 [96] := by
  apply Row.certified row149_92C ha
  decide +kernel
private def row149_94C : Row.Cert := cliques% "98,51;95,54;94,55;93,56;8,24;92,57;87,62;86,63;85,64;82,67;81,68;74,75;50,99;22,66;33,88;71,78;69,80;65,84;59,90;58,91;7,42;14,35;53,96;48,16;44,77;21,28;70,30;4,12;2,6;3,15;10,40;60,20;5,45;36,18;9,72"
theorem row149_94 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 149 33 [98, 99] := by
  apply Row.certified row149_94C ha
  decide +kernel
private def row149_96C : Row.Cert := cliques% "98,51;95,54;94,55;93,56;8,24;92,57;87,62;86,63;85,64;82,67;81,68;74,75;50,99;22,66;33,88;71,78;69,80;65,84;59,90;58,91;7,42;14,35;53,96;48,16;49,100;47,102;44,77;21,28;70,30;4,12;2,6;3,15;10,40;60,20;5,45;36,18;9,72"
theorem row149_96 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 149 35 [100, 102] := by
  apply Row.certified row149_96C ha
  decide +kernel
private def row151_88C : Row.Cert := cliques% "92,59;87,64;86,65;85,66;33,88;82,69;81,70;76,75;74,77;71,80;67,84;61,90;39,78;27,54;16,48;2,6;3,15;35,14;63,18;9,45;5,20;10,30;40,24;8,56;72,36;60,12;4,28;21,42;7,91"
theorem row151_88 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 151 27 [91, 92] := by
  apply Row.certified row151_88C ha
  decide +kernel
private def row151_90C : Row.Cert := cliques% "94,57;93,58;92,59;87,64;86,65;85,66;33,88;82,69;81,70;76,75;74,77;71,80;67,84;61,90;39,78;27,54;16,48;2,6;3,15;35,14;63,18;9,45;5,20;10,30;40,24;8,56;72,36;60,12;4,28;21,42;7,91"
theorem row151_90 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 151 29 [93, 94] := by
  apply Row.certified row151_90C ha
  decide +kernel
private def row151_92C : Row.Cert := cliques% "95,56;8,24;94,57;93,58;92,59;87,64;86,65;85,66;55,96;33,88;82,69;81,70;76,75;74,77;71,80;48,16;67,84;61,90;39,78;27,54;2,6;3,15;35,14;63,18;9,72;10,40;91,7;42,21;28,4;5,45;36,12,60;30,20"
theorem row151_92 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 151 31 [95, 96] := by
  apply Row.certified row151_92C ha
  decide +kernel
private def row151_94C : Row.Cert := cliques% "98,53;95,56;8,24;94,57;93,58;92,59;87,64;86,65;85,66;55,96;33,88;22,99;82,69;81,70;76,75;74,77;71,80;48,16;67,84;61,90;39,78;27,54;2,6;3,15;35,14;63,18;9,72;10,40;91,7;42,21;28,4;5,45;36,12,60;30,20"
theorem row151_94 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 151 33 [98, 99] := by
  apply Row.certified row151_94C ha
  decide +kernel
private def row151_96C : Row.Cert := cliques% "98,53;95,56;8,24;94,57;93,58;92,59;87,64;86,65;85,66;55,96;33,88;22,99;82,69;81,70;76,75;74,77;71,80;48,16;67,84;61,90;49,102;51,100;39,78;27,54;2,6;3,15;35,14;63,18;9,72;10,40;91,7;42,21;28,4;5,45;36,12,60;30,20"
theorem row151_96 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 151 35 [100, 102] := by
  apply Row.certified row151_96C ha
  decide +kernel
private def row157_88C : Row.Cert := cliques% "92,65;87,70;86,71;85,72;82,75;81,76;69,88;33,66;67,90;44,77;39,78;91,7;27,54;16,48;80,20;5,45;9,18;2,6;3,15;35,63;14,42,84;56,8;21,28;4,12;36,60;30,10;40,24"
theorem row157_88 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 157 27 [92] := by
  apply Row.certified row157_88C ha
  decide +kernel
private def row157_90C : Row.Cert := cliques% "94,63;93,64;92,65;87,70;86,71;85,72;82,75;81,76;69,88;33,66;67,90;44,77;39,78;91,7;27,54;16,48;80,20;5,45;9,18;2,6;3,15;35,14;10,30;40,24;8,56;42,21;28,4;84,12,60"
theorem row157_90 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 157 28 [94] := by
  apply Row.certified row157_90C ha
  decide +kernel
private def row157_92C : Row.Cert := cliques% "95,62;94,63;93,64;92,65;87,70;86,71;85,72;82,75;81,76;69,88;33,66;67,90;61,96;44,77;39,78;91,7;27,54;16,48;80,20;5,45;9,18;2,6;3,15;35,14;10,30;40,24;8,56;42,21;28,4;84,12,60"
theorem row157_92 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 157 29 [95, 96] := by
  apply Row.certified row157_92C ha
  decide +kernel
private def row157_94C : Row.Cert := cliques% "98,59;95,62;94,63;93,64;92,65;87,70;86,71;85,72;82,75;81,76;69,88;33,66;22,99;67,90;61,96;44,77;39,78;91,7;27,54;16,48;80,20;5,45;9,18;2,6;3,15;35,14;10,30;40,24;8,56;42,21;28,4;84,12,60"
theorem row157_94 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 157 31 [98, 99] := by
  apply Row.certified row157_94C ha
  decide +kernel
private def row157_96C : Row.Cert := cliques% "98,59;95,62;94,63;93,64;92,65;87,70;86,71;85,72;82,75;81,76;69,88;33,66;55,102;22,99;67,90;61,96;57,100;44,77;39,78;91,7;27,54;16,48;80,20;5,45;9,18;2,6;3,15;35,14;10,30;40,24;8,56;42,21;28,4;84,12,60"
theorem row157_96 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 157 33 [100, 102] := by
  apply Row.certified row157_96C ha
  decide +kernel
private def row157_98C : Row.Cert := cliques% "98,59;95,62;94,63;93,64;92,65;87,70;86,71;85,72;82,75;81,76;69,88;33,66;55,102;22,99;67,90;61,96;57,100;53,104;52,105;44,77;39,78;91,7;27,54;16,48;80,20;5,45;9,18;2,6;3,15;35,14;10,30;40,24;8,56;42,21;28,4;84,12,60"
theorem row157_98 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 157 35 [104, 105] := by
  apply Row.certified row157_98C ha
  decide +kernel
private def row163_90C : Row.Cert := cliques% "94,69;93,70;92,71;87,76;86,77;85,78;82,81;55,66;33,88;50,75;27,54;16,48;80,20;5,45;2,6;3,15;35,14;63,18;9,72;91,7;56,8;24,40;10,90,30;42,21;28,4;84,12,60"
theorem row163_90 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 163 27 [94] := by
  apply Row.certified row163_90C ha
  decide +kernel
private def row163_92C : Row.Cert := cliques% "95,68;94,69;93,70;92,71;87,76;86,77;85,78;82,81;67,96;55,66;33,88;50,75;27,54;16,48;80,20;5,45;2,6;3,15;35,14;63,18;9,72;91,7;56,8;24,40;10,90,30;42,21;28,4;84,12,60"
theorem row163_92 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 163 28 [95, 96] := by
  apply Row.certified row163_92C ha
  decide +kernel
private def row163_94C : Row.Cert := cliques% "98,65;95,68;94,69;93,70;92,71;87,76;86,77;85,78;82,81;67,96;64,99;22,66;33,88;50,75;27,54;16,48;80,20;5,45;2,6;3,15;35,14;63,18;9,72;91,7;56,8;24,40;10,90,30;42,21;28,4;84,12,60"
theorem row163_94 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 163 30 [98, 99] := by
  apply Row.certified row163_94C ha
  decide +kernel
private def row163_96C : Row.Cert := cliques% "98,65;95,68;94,69;93,70;92,71;87,76;86,77;85,78;82,81;67,96;64,99;22,66;33,88;61,102;50,75;27,54;25,100;16,48;80,20;5,45;2,6;3,15;35,14;63,18;9,72;91,7;56,8;24,40;10,90,30;42,21;28,4;84,12,60"
theorem row163_96 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 163 32 [100, 102] := by
  apply Row.certified row163_96C ha
  decide +kernel
private def row163_98C : Row.Cert := cliques% "98,65;95,68;94,69;93,70;92,71;87,76;86,77;85,78;82,81;67,96;64,99;22,66;33,88;61,102;59,104;58,105;50,75;27,54;25,100;16,48;80,20;5,45;2,6;3,15;35,14;63,18;9,72;91,7;56,8;24,40;10,90,30;42,21;28,4;84,12,60"
theorem row163_98 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 163 34 [104, 105] := by
  apply Row.certified row163_98C ha
  decide +kernel
private def row163_100C : Row.Cert := cliques% "106,57;98,65;95,68;94,69;93,70;92,71;87,76;86,77;85,78;82,81;67,96;64,99;22,66;55,108;33,88;61,102;59,104;58,105;50,75;27,54;25,100;16,48;80,20;5,45;2,6;3,15;35,14;63,18;9,72;91,7;56,8;24,40;10,90,30;42,21;28,4;84,12,60"
theorem row163_100 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 163 36 [106, 108] := by
  apply Row.certified row163_100C ha
  decide +kernel
private def row167_92C : Row.Cert := cliques% "95,72;93,74;92,75;87,80;86,81;85,82;76,91;7,42;56,8;71,96;55,66;33,88;44,77;21,28;70,30;4,12;39,78;27,54;16,48;24,40;2,6;3,15;10,90;35,14;84,63;18,9;45,5;20,60"
theorem row167_92 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 167 27 [96] := by
  apply Row.certified row167_92C ha
  decide +kernel
private def row167_94C : Row.Cert := cliques% "98,69;95,72;93,74;92,75;87,80;86,81;85,82;76,91;7,42;56,8;71,96;68,99;22,66;33,88;44,77;21,28;70,30;4,12;39,78;27,54;16,48;24,40;2,6;3,15;10,90;35,14;84,63;18,9;45,5;20,60"
theorem row167_94 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 167 28 [98, 99] := by
  apply Row.certified row167_94C ha
  decide +kernel
private def row167_96C : Row.Cert := cliques% "98,69;95,72;93,74;92,75;87,80;86,81;85,82;76,91;7,42;56,8;71,96;68,99;22,66;33,88;67,100;65,102;44,77;21,28;70,30;4,12;39,78;27,54;16,48;24,40;2,6;3,15;10,90;35,14;84,63;18,9;45,5;20,60"
theorem row167_96 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 167 30 [100, 102] := by
  apply Row.certified row167_96C ha
  decide +kernel
private def row167_98C : Row.Cert := cliques% "98,69;95,72;93,74;92,75;87,80;86,81;85,82;76,91;7,42;56,8;71,96;68,99;22,66;33,88;67,100;62,105;51,102;65,104;44,77;21,28;70,30;4,12;39,78;27,54;16,48;24,40;2,6;3,15;10,90;35,14;84,63;18,9;45,5;20,60"
theorem row167_98 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 167 32 [104, 105] := by
  apply Row.certified row167_98C ha
  decide +kernel
private def row167_100C : Row.Cert := cliques% "106,61;98,69;95,72;93,74;92,75;87,80;86,81;85,82;76,91;7,42;56,8;71,96;68,99;22,66;33,88;67,100;62,105;59,108;51,102;65,104;44,77;21,28;70,30;4,12;39,78;27,54;16,48;24,40;2,6;3,15;10,90;35,14;84,63;18,9;45,5;20,60"
theorem row167_100 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 167 34 [106, 108] := by
  apply Row.certified row167_100C ha
  decide +kernel
private def row167_102C : Row.Cert := cliques% "111,56;8,24;106,61;98,69;95,72;93,74;92,75;87,80;86,81;85,82;76,91;7,42;71,96;48,16;68,99;22,66;33,88;67,100;62,105;59,108;57,110;51,102;65,104;44,77;21,28;70,30;4,12;39,78;27,54;2,6;3,15;35,14;84,63;10,40;20,5;60,36;45,9;18,90"
theorem row167_102 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 167 36 [110, 111] := by
  apply Row.certified row167_102C ha
  decide +kernel
private def row173_94C : Row.Cert := cliques% "98,75;95,78;93,80;92,81;87,86;85,88;33,66;22,99;82,91;7,42;44,77;21,28;70,30;4,12;32,96;27,54;16,48;2,6;3,15;35,14;84,63;10,40;24,8;56,72;9,18;90,45;36,60;20,5"
theorem row173_94 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 173 27 [99] := by
  apply Row.certified row173_94C ha
  decide +kernel
private def row173_96C : Row.Cert := cliques% "98,75;95,78;93,80;92,81;87,86;85,88;33,66;22,99;82,91;7,42;71,102;44,77;21,28;70,30;4,12;32,96;27,54;25,100;16,48;2,6;3,15;35,14;84,63;10,40;24,8;56,72;9,18;90,45;36,60;20,5"
theorem row173_96 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 173 28 [100, 102] := by
  apply Row.certified row173_96C ha
  decide +kernel
private def row173_98C : Row.Cert := cliques% "98,75;95,78;93,80;92,81;87,86;85,88;33,66;22,99;82,91;7,42;71,102;69,104;68,105;44,77;21,28;70,30;4,12;32,96;27,54;25,100;16,48;2,6;3,15;35,14;84,63;10,40;24,8;56,72;9,18;90,45;36,60;20,5"
theorem row173_98 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 173 30 [104, 105] := by
  apply Row.certified row173_98C ha
  decide +kernel
private def row173_100C : Row.Cert := cliques% "106,67;98,75;95,78;93,80;92,81;87,86;85,88;33,66;22,99;82,91;7,42;71,102;69,104;65,108;68,105;44,77;21,28;70,30;4,12;32,96;27,54;25,100;16,48;2,6;3,15;35,14;84,63;10,40;24,8;56,72;9,18;90,45;36,60;20,5"
theorem row173_100 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 173 32 [106, 108] := by
  apply Row.certified row173_100C ha
  decide +kernel
private def row173_102C : Row.Cert := cliques% "111,62;106,67;98,75;95,78;93,80;92,81;87,86;85,88;33,66;22,99;82,91;7,42;71,102;69,104;65,108;68,105;44,77;21,28;70,30;4,12;32,96;27,54;25,100;16,48;11,110;2,6;3,15;35,14;84,63;10,40;24,8;56,72;9,18;90,45;36,60;20,5"
theorem row173_102 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 173 34 [110, 111] := by
  apply Row.certified row173_102C ha
  decide +kernel
private def row173_104C : Row.Cert := cliques% "111,62;106,67;98,75;95,78;93,80;92,81;87,86;85,88;33,66;22,99;82,91;7,42;71,102;69,104;65,108;68,105;61,112;16,48;59,114;44,77;96,32;21,28;70,30;4,12;27,54;25,100;11,110;2,6;3,15;35,14;84,63;10,40;24,8;56,72;9,18;90,45;36,60;20,5"
theorem row173_104 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 173 36 [112, 114] := by
  apply Row.certified row173_104C ha
  decide +kernel
private def row179_92C : Row.Cert := cliques% "95,84;94,85;93,86;92,87;55,66;33,88;50,75;44,77;39,78;91,7;32,96;27,54;16,48;80,20;5,45;2,6;3,15;35,14;63,18;9,72;56,8;24,40;10,90,30;70,28;21,42;4,12;60,36"
theorem row179_92 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 179 27 [96] := by
  apply Row.certified row179_92C ha
  decide +kernel
private def row179_94C : Row.Cert := cliques% "98,81;95,84;94,85;93,86;92,87;55,66;33,88;22,99;50,75;44,77;39,78;91,7;32,96;27,54;16,48;80,20;5,45;2,6;3,15;35,14;63,18;9,72;56,8;24,40;10,90,30;70,28;21,42;4,12;60,36"
theorem row179_94 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 179 28 [98, 99] := by
  apply Row.certified row179_94C ha
  decide +kernel
private def row179_96C : Row.Cert := cliques% "98,81;95,84;94,85;93,86;92,87;55,66;33,88;22,99;51,102;50,75;44,77;39,78;91,7;32,96;27,54;25,100;16,48;80,20;5,45;2,6;3,15;35,14;63,18;9,72;56,8;24,40;10,90,30;70,28;21,42;4,12;60,36"
theorem row179_96 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 179 30 [100, 102] := by
  apply Row.certified row179_96C ha
  decide +kernel
private def row179_98C : Row.Cert := cliques% "98,81;95,84;94,85;93,86;92,87;74,105;65,104;55,66;33,88;22,99;51,102;50,75;44,77;39,78;91,7;32,96;27,54;25,100;16,48;80,20;5,45;2,6;3,15;35,14;63,18;9,72;56,8;24,40;10,90,30;70,28;21,42;4,12;60,36"
theorem row179_98 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 179 32 [104, 105] := by
  apply Row.certified row179_98C ha
  decide +kernel
private def row179_100C : Row.Cert := cliques% "98,81;95,84;94,85;93,86;92,87;74,105;71,108;65,104;55,66;33,88;22,99;51,102;50,75;44,77;39,78;91,7;32,96;27,54;25,100;16,48;80,20;5,45;2,6;3,15;35,14;63,18;9,72;56,8;24,40;10,90,30;70,28;21,42;4,12;60,36"
theorem row179_100 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 179 34 [108] := by
  apply Row.certified row179_100C ha
  decide +kernel
private def row179_102C : Row.Cert := cliques% "111,68;98,81;95,84;94,85;93,86;92,87;74,105;71,108;69,110;65,104;55,66;33,88;22,99;51,102;50,75;44,77;39,78;91,7;32,96;27,54;25,100;16,48;80,20;5,45;2,6;3,15;35,14;63,18;9,72;56,8;24,40;10,90,30;70,28;21,42;4,12;60,36"
theorem row179_102 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 179 35 [110, 111] := by
  apply Row.certified row179_102C ha
  decide +kernel
private def row181_96C : Row.Cert := cliques% "95,86;94,87;93,88;33,66;22,99;85,96;81,100;51,102;50,75;44,77;39,78;27,54;16,48;80,20;5,45;2,6;3,15;35,14;63,18;9,72;56,8;24,40;10,90,30;70,28;21,42;7,91;4,12;84,60"
theorem row181_96 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 181 27 [100, 102] := by
  apply Row.certified row181_96C ha
  decide +kernel
private def row181_98C : Row.Cert := cliques% "95,86;94,87;93,88;33,66;22,99;85,96;81,100;76,105;65,104;51,102;50,75;44,77;39,78;27,54;16,48;80,20;5,45;2,6;3,15;35,14;63,18;9,72;56,8;24,40;10,90,30;70,28;21,42;7,91;4,12;84,60"
theorem row181_98 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 181 29 [104, 105] := by
  apply Row.certified row181_98C ha
  decide +kernel
private def row181_100C : Row.Cert := cliques% "106,75;95,86;94,87;93,88;33,66;22,99;85,96;81,100;76,105;65,104;51,102;44,77;39,78;27,54;108,36;16,48;80,20;5,45;2,6;3,15;35,14;63,18;9,72;56,8;24,40;10,90,30;70,28;21,42;7,91;4,12;84,60"
theorem row181_100 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 181 31 [108] := by
  apply Row.certified row181_100C ha
  decide +kernel
private def row181_102C : Row.Cert := cliques% "111,70;106,75;95,86;94,87;93,88;33,66;22,99;85,96;81,100;76,105;71,110;65,104;51,102;44,77;39,78;27,54;108,36;16,48;80,20;5,45;2,6;3,15;35,14;63,18;9,72;56,8;24,40;10,30,90;91,7;42,21;28,4;12,60,84"
theorem row181_102 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 181 32 [110, 111] := by
  apply Row.certified row181_102C ha
  decide +kernel
private def row181_104C : Row.Cert := cliques% "111,70;106,75;95,86;94,87;93,88;33,66;22,99;85,96;81,100;76,105;71,110;69,112;16,48;80,20;5,45;67,114;65,104;51,102;44,77;39,78;27,54;108,36;2,6;3,15;35,14;63,18;9,72;56,8;24,40;10,30,90;91,7;42,21;28,4;12,60,84"
theorem row181_104 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 181 34 [112, 114] := by
  apply Row.certified row181_104C ha
  decide +kernel
private def row181_108C : Row.Cert := cliques% "118,63;116,65;115,66;33,88;22,99;111,70;106,75;95,86;94,87;85,96;81,100;76,105;71,110;69,112;16,48;80,20;5,45;67,114;64,117;51,102;44,77;104,24;8,56;39,78;27,54;108,36;2,6;3,15;35,14;18,9;72,90;91,7;10,40;30,42;21,28;4,12;84,60"
theorem row181_108 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 181 36 [118] := by
  apply Row.certified row181_108C ha
  decide +kernel
private def row191_100C : Row.Cert := cliques% "106,85;98,93;95,96;92,99;22,66;33,88;87,104;86,105;51,102;50,75;44,77;39,78;27,54;108,36;25,100;91,7;16,48;80,20;5,45;2,6;3,15;35,14;63,18;9,72;56,8;24,40;10,90,30;70,28;21,42;4,12;84,60"
theorem row191_100 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 191 30 [106, 108] := by
  apply Row.certified row191_100C ha
  decide +kernel
private def row191_102C : Row.Cert := cliques% "111,80;106,85;98,93;95,96;92,99;22,66;33,88;87,104;86,105;81,110;51,102;50,75;44,77;39,78;27,54;108,36;25,100;91,7;16,48;2,6;3,15;35,14;63,18;9,45;5,20;21,28;70,30;4,12;84,42;56,8;24,72;90,10;40,60"
theorem row191_102 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 191 32 [111] := by
  apply Row.certified row191_102C ha
  decide +kernel
private def row191_104C : Row.Cert := cliques% "87,104;50,75;51,102;93,98;44,77;39,78;86,105;106,85;32,96;92,99;22,66;33,88;57,114;11,110;111,80;27,54;108,36;2,6;3,15;25,100;91,7;35,14;63,18;9,72;56,8;48,16;112,84;42,21;28,70;4,12;24,40;10,90,30;60,20;5,45"
theorem row191_104 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 191 33 [112, 114] := by
  apply Row.certified row191_104C ha
  decide +kernel
private def row191_106C : Row.Cert := cliques% "95,96;26,78;65,104;27,54;108,36;115,76;93,98;111,80;11,110;44,77;25,100;91,7;34,102;116,75;38,114;2,6;3,15;55,66;33,88;22,99;85,106;86,105;70,28;21,42;4,12;56,8;14,35;63,84;112,16;48,24;72,9;18,90;45,5;20,30,60;40,10"
theorem row191_106 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 191 35 [116] := by
  apply Row.certified row191_106C ha
  decide +kernel
private def row191_108C : Row.Cert := cliques% "93,98;55,66;33,88;22,99;39,78;25,100;91,7;111,80;74,117;32,96;34,102;87,104;106,85;115,76;11,110;50,75;86,105;38,114;44,77;2,6;3,15;27,54;108,36;35,63;18,9;14,42,84;112,16;48,24;8,56;72,90;21,28;70,30;45,5;10,40;4,12;60,20"
theorem row191_108 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 191 36 [118] := by
  apply Row.certified row191_108C ha
  decide +kernel
private def row193_100C : Row.Cert := cliques% "106,87;98,95;94,99;22,66;33,88;93,100;85,108;65,104;51,102;50,75;44,77;39,78;91,7;32,96;27,54;16,48;80,20;5,45;2,6;3,15;35,14;63,18;9,72;56,8;24,40;10,90,30;70,105;42,21;28,4;84,12,60"
theorem row193_100 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 193 30 [106, 108] := by
  apply Row.certified row193_100C ha
  decide +kernel
private def row193_102C : Row.Cert := cliques% "111,82;106,87;98,95;94,99;22,66;33,88;93,100;85,108;65,104;51,102;50,75;44,77;39,78;91,7;32,96;27,54;16,48;80,20;5,45;11,110;2,6;3,15;35,14;63,18;9,72;56,8;24,40;10,90,30;70,105;42,21;28,4;84,12,60"
theorem row193_102 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 193 32 [110, 111] := by
  apply Row.certified row193_102C ha
  decide +kernel
private def row193_104C : Row.Cert := cliques% "111,82;106,87;98,95;94,99;22,66;33,88;93,100;85,108;81,112;16,48;96,32;80,20;5,45;65,104;57,114;51,102;50,75;44,77;39,78;91,7;27,54;11,110;2,6;3,15;35,14;63,18;9,72;56,8;24,40;10,90,30;70,105;42,21;28,4;84,12,60"
theorem row193_104 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 193 34 [112, 114] := by
  apply Row.certified row193_104C ha
  decide +kernel
private def row193_108C : Row.Cert := cliques% "118,75;116,77;115,78;111,82;106,87;98,95;94,99;22,66;33,88;93,100;85,108;81,112;16,48;96,32;80,20;5,45;76,117;65,104;57,114;51,102;91,7;27,54;11,110;2,6;3,15;35,14;63,18;9,72;56,8;24,40;10,90,30;70,105;42,21;28,4;84,12,60"
theorem row193_108 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 193 36 [118] := by
  apply Row.certified row193_108C ha
  decide +kernel
private def row197_102C : Row.Cert := cliques% "111,86;106,91;7,42;98,99;22,66;33,88;95,102;93,104;92,105;87,110;50,75;44,77;21,28;70,30;4,12;39,78;32,96;27,54;108,36;25,100;16,48;80,20;5,45;2,6;3,15;35,14;84,63;18,9;60,40;10,90;72,24;8,56"
theorem row197_102 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 197 31 [111] := by
  apply Row.certified row197_102C ha
  decide +kernel
private def row197_104C : Row.Cert := cliques% "111,86;106,91;7,42;98,99;22,66;33,88;95,102;93,104;92,105;87,110;85,112;16,48;96,32;80,20;5,45;57,114;50,75;44,77;21,28;70,30;4,12;39,78;27,54;108,36;25,100;2,6;3,15;35,14;84,63;18,9;60,40;10,90;72,24;8,56"
theorem row197_104 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 197 32 [112, 114] := by
  apply Row.certified row197_104C ha
  decide +kernel
private def row197_106C : Row.Cert := cliques% "116,81;115,82;111,86;106,91;7,42;98,99;22,66;33,88;95,102;93,104;92,105;87,110;85,112;16,48;96,32;80,20;5,45;57,114;50,75;44,77;21,28;70,30;4,12;39,78;27,54;108,36;25,100;2,6;3,15;35,14;84,63;18,9;60,40;10,90;72,24;8,56"
theorem row197_106 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 197 34 [115, 116] := by
  apply Row.certified row197_106C ha
  decide +kernel
private def row197_108C : Row.Cert := cliques% "116,81;115,82;111,86;106,91;7,42;98,99;22,66;33,88;95,102;93,104;92,105;87,110;85,112;16,48;96,32;57,114;52,117;80,20;5,45;50,75;44,77;21,28;70,30;4,12;39,78;27,54;108,36;25,100;2,6;3,15;35,14;84,63;18,9;60,40;10,90;72,24;8,56"
theorem row197_108 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 197 36 [118] := by
  apply Row.certified row197_108C ha
  decide +kernel
private def row199_100C : Row.Cert := cliques% "106,93;95,104;94,105;55,66;33,88;22,99;51,102;50,75;44,77;39,78;32,96;27,54;25,100;16,48;80,20;5,45;2,6;3,15;35,14;63,18;9,72;56,8;24,40;10,90,30;70,28;21,42;7,91;108,36;4,12;84,60"
theorem row199_100 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 199 30 [108] := by
  apply Row.certified row199_100C ha
  decide +kernel
private def row199_102C : Row.Cert := cliques% "111,88;33,66;22,99;106,93;95,104;94,105;51,102;50,75;44,77;39,78;32,96;27,54;25,100;16,48;80,20;5,45;11,110;2,6;3,15;35,14;63,18;9,72;56,8;24,40;10,90,30;70,28;21,42;7,91;108,36;4,12;84,60"
theorem row199_102 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 199 31 [111] := by
  apply Row.certified row199_102C ha
  decide +kernel
private def row199_104C : Row.Cert := cliques% "111,88;33,66;22,99;106,93;95,104;94,105;87,112;16,48;96,32;80,20;5,45;85,114;51,102;50,75;44,77;39,78;27,54;25,100;11,110;2,6;3,15;35,14;63,18;9,72;56,8;24,40;10,90,30;70,28;21,42;7,91;108,36;4,12;84,60"
theorem row199_104 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 199 32 [112, 114] := by
  apply Row.certified row199_104C ha
  decide +kernel
private def row199_108C : Row.Cert := cliques% "118,81;115,84;111,88;33,66;22,99;106,93;95,104;94,105;87,112;16,48;96,32;80,20;5,45;85,114;82,117;51,102;50,75;44,77;39,78;27,54;25,100;11,110;2,6;3,15;35,14;63,18;9,72;56,8;24,40;10,90,30;70,28;21,42;7,91;108,36;60,12"
theorem row199_108 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 199 34 [117, 118] := by
  apply Row.certified row199_108C ha
  decide +kernel
private def row199_111C : Row.Cert := cliques% "52,117;118,81;121,78;11,110;55,66;33,88;22,99;65,104;85,114;115,84;106,93;44,77;32,96;25,100;2,6;3,15;75,50;27,54;94,105;87,112;16,48;119,80;34,102;70,28;21,42;14,35;63,18;7,91;108,36;4,12;9,45;5,20;56,8;24,120,72;40,60;90,30,10"
theorem row199_111 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 199 36 [120, 121] := by
  apply Row.certified row199_111C ha
  decide +kernel
private def row211_108C : Row.Cert := cliques% "118,93;116,95;115,96;111,100;106,105;94,117;65,104;57,114;55,66;33,88;22,99;51,102;50,75;44,77;39,78;91,7;27,54;108,36;11,110;2,6;3,15;35,14;63,18;9,45;5,20;80,48;16,112;21,28;70,30;4,12;84,42;56,8;24,72;90,10;40,60"
theorem row211_108 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 211 34 [118] := by
  apply Row.certified row211_108C ha
  decide +kernel
private def row211_111C : Row.Cert := cliques% "92,119;26,78;115,96;65,104;11,110;118,93;121,90;34,102;95,116;50,75;44,77;57,114;25,100;27,54;108,36;106,105;94,117;2,6;3,15;55,66;33,88;22,99;112,16;48,80;35,63;18,9;45,5;14,84,42;21,28;70,30;10,40;4,12;20,60;7,91;56,72;120,8,24"
theorem row211_111 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 211 35 [119, 120, 121] := by
  apply Row.certified row211_111C ha
  decide +kernel
private def row223_117C : Row.Cert := cliques% "128,95;125,98;124,99;22,66;33,88;123,100;121,102;119,104;118,105;115,108;111,112;16,48;96,32;106,117;57,114;50,75;44,77;39,78;91,7;27,54;11,110;2,6;3,15;35,14;80,20;5,45;9,18;63,84;4,28;70,126;21,42;56,8;36,12,60;90,10,30;40,24,120"
theorem row223_117 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 223 35 [125, 126, 128] := by
  apply Row.certified row223_117C ha
  decide +kernel
private def row227_106C : Row.Cert := cliques% "116,111;115,112;16,48;96,32;80,20;5,45;65,104;57,114;55,66;33,88;22,99;51,102;50,75;44,77;39,78;91,7;27,54;108,36;25,100;11,110;2,6;3,15;35,14;63,18;9,72;56,8;24,40;10,90,30;70,105;42,21;28,4;12,60,84"
theorem row227_106 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 227 33 [116] := by
  apply Row.certified row227_106C ha
  decide +kernel
private def row227_108C : Row.Cert := cliques% "116,111;115,112;16,48;96,32;80,20;5,45;65,104;57,114;55,66;33,88;22,99;52,117;51,102;50,75;44,77;39,78;91,7;27,54;108,36;25,100;11,110;2,6;3,15;35,14;63,18;9,72;56,8;24,40;10,90,30;70,105;42,21;28,4;12,60,84"
theorem row227_108 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 227 34 [118] := by
  apply Row.certified row227_108C ha
  decide +kernel
private def row227_111C : Row.Cert := cliques% "121,106;119,108;116,111;115,112;16,48;96,32;65,104;57,114;55,66;33,88;22,99;52,117;51,102;50,75;44,77;39,78;91,7;27,54;25,100;11,110;2,6;3,15;35,14;63,18;9,45;5,20;80,120;8,56;4,28;70,105;21,42;84,12,60;36,72;24,40;10,30,90"
theorem row227_111 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 227 35 [120, 121] := by
  apply Row.certified row227_111C ha
  decide +kernel
private def row229_111C : Row.Cert := cliques% "121,108;119,110;118,111;115,114;65,104;55,66;33,88;22,99;52,117;51,102;50,75;44,77;39,78;91,7;32,96;27,54;25,100;2,6;3,15;35,14;63,18;9,45;5,20;80,48;16,112;4,28;70,105;21,42;84,12,60;36,72;56,8;24,40,120;30,10,90"
theorem row229_111 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 229 35 [121] := by
  apply Row.certified row229_111C ha
  decide +kernel
private def row229_114C : Row.Cert := cliques% "106,123;52,117;39,78;91,7;118,111;27,54;115,114;44,77;55,66;33,88;22,99;25,100;124,105;50,75;11,110;32,96;121,108;51,102;65,104;2,6;3,15;35,14;63,18;9,45;5,20;80,48;16,112;70,28;21,42;4,12;84,60;36,72;56,8;24,120,40;10,90,30"
theorem row229_114 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 229 36 [124] := by
  apply Row.certified row229_114C ha
  decide +kernel
private def row233_111C : Row.Cert := cliques% "32,96;119,114;51,102;121,112;16,48;11,110;55,66;33,88;22,99;39,78;91,7;44,77;25,100;115,118;2,6;3,15;75,50;27,54;108,36;52,117;65,104;35,14;63,18;9,72;56,8;80,20;5,45;4,28;70,105;21,42;84,12,60;90,30,10;40,24,120"
theorem row233_111 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 233 35 [121] := by
  apply Row.certified row233_111C ha
  decide +kernel
private def row233_114C : Row.Cert := cliques% "39,78;91,7;38,114;122,111;25,100;118,115;65,104;44,77;52,117;34,102;121,112;16,48;96,32;55,66;33,88;22,99;11,110;2,6;3,15;75,50;27,54;108,36;35,63;18,9;14,84,42;56,8;21,28;4,12;70,105;80,20;5,45;24,120,72;40,60;90,10,30"
theorem row233_114 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 233 36 [124] := by
  apply Row.certified row233_114C ha
  decide +kernel
private def row239_114C : Row.Cert := cliques% "124,115;123,116;122,117;121,118;119,120;65,104;57,114;55,66;33,88;22,99;51,102;50,75;44,77;39,78;91,7;32,96;27,54;108,36;25,100;11,110;2,6;3,15;35,14;63,18;9,72;56,8;80,48;16,112;24,40;10,90,30;70,28;4,12;84,60;20,5;45,105;42,21"
theorem row239_114 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 239 35 [123, 124] := by
  apply Row.certified row239_114C ha
  decide +kernel
private def row241_114C : Row.Cert := cliques% "124,117;123,118;122,119;121,120;65,104;57,114;55,66;33,88;22,99;51,102;50,75;44,77;39,78;91,7;32,96;27,54;108,36;25,100;11,110;2,6;3,15;35,14;63,18;9,72;56,8;80,48;16,112;24,40;10,90,30;70,28;4,12;84,60;20,5;45,105;42,21"
theorem row241_114 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 241 35 [124] := by
  apply Row.certified row241_114C ha
  decide +kernel
private def row241_117C : Row.Cert := cliques% "125,116;124,117;123,118;122,119;121,120;115,126;65,104;57,114;55,66;33,88;22,99;51,102;50,75;44,77;39,78;91,7;32,96;27,54;108,36;25,100;11,110;2,6;3,15;35,14;63,18;9,72;56,8;80,48;16,112;24,40;10,90,30;70,28;4,12;84,60;20,5;45,105;42,21"
theorem row241_117 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 241 36 [126, 128] := by
  apply Row.certified row241_117C ha
  decide +kernel
private def row251_120C : Row.Cert := cliques% "129,122;128,123;125,126;121,130;39,78;91,7;119,132;44,77;65,104;57,114;55,66;33,88;22,99;52,117;51,102;50,75;32,96;27,54;108,36;25,100;11,110;2,6;3,15;35,14;63,18;9,45;5,20;80,48;16,112;4,12;84,28;70,105;21,42;56,8;24,120,72;40,10;90,30,60"
theorem row251_120 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 251 36 [129, 130, 132] := by
  apply Row.certified row251_120C ha
  decide +kernel
theorem done : Target.Need1 :=
  nextLevel (consClaim (extract Strong327.LargerRows_73_62 0 62 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_83_64 0 64 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_79_65 0 65 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_89_67 0 67 (by decide +kernel)) (consClaim (extract row101_69 0 69 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_97_70 0 70 (by decide +kernel)) (consClaim (extract row103_71 0 71 (by decide +kernel)) (consClaim (extract row107_74 0 74 (by decide +kernel)) (consClaim (extract row109_74 0 75 (by decide +kernel)) (consClaim (extract row113_76 0 76 (by decide +kernel)) (consClaim (extract row127_78 0 80 (by decide +kernel)) (consClaim (extract row131_80 0 82 (by decide +kernel)) (consClaim (extract row137_82 0 85 (by decide +kernel)) (consClaim (extract row139_84 0 86 (by decide +kernel)) (consClaim (extract row149_86 0 90 (by decide +kernel)) (consClaim (extract row151_88 0 91 (by decide +kernel)) (consClaim (extract row157_88 0 92 (by decide +kernel)) (consClaim (extract row163_90 0 94 (by decide +kernel)) (consClaim (extract row167_92 0 96 (by decide +kernel)) (consClaim (extract row179_92 0 96 (by decide +kernel)) (consClaim (extract row173_94 0 99 (by decide +kernel)) (consClaim (extract row181_96 0 100 (by decide +kernel)) (consClaim (extract Strong327.FractionRows_1_96 0 102 (by decide +kernel)) (nilClaim)))))))))))))))))))))))) (
  nextLevel (consClaim (extract Strong327.LargerRows_73_63 0 63 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_79_66 0 66 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_83_66 0 66 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_89_68 0 68 (by decide +kernel)) (consClaim (extract row101_70 0 70 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_97_71 0 71 (by decide +kernel)) (consClaim (extract row103_72 0 72 (by decide +kernel)) (consClaim (extract row107_74 1 75 (by decide +kernel)) (consClaim (extract row109_76 0 76 (by decide +kernel)) (consClaim (extract row113_76 1 77 (by decide +kernel)) (consClaim (extract row127_80 0 82 (by decide +kernel)) (consClaim (extract row131_82 0 84 (by decide +kernel)) (consClaim (extract row137_84 0 86 (by decide +kernel)) (consClaim (extract row139_84 1 87 (by decide +kernel)) (consClaim (extract row149_88 0 91 (by decide +kernel)) (consClaim (extract row151_88 1 92 (by decide +kernel)) (consClaim (extract row157_90 0 94 (by decide +kernel)) (consClaim (extract row163_92 0 95 (by decide +kernel)) (consClaim (extract row167_94 0 98 (by decide +kernel)) (consClaim (extract row179_94 0 98 (by decide +kernel)) (consClaim (extract row173_96 0 100 (by decide +kernel)) (consClaim (extract row181_96 1 102 (by decide +kernel)) (consClaim (extract Strong327.FractionRows_1_97 0 104 (by decide +kernel)) (nilClaim)))))))))))))))))))))))) (
  nextLevel (consClaim (extract Strong327.LargerRows_73_64 0 64 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_79_68 0 68 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_83_69 0 69 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_89_70 0 70 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_97_72 0 72 (by decide +kernel)) (consClaim (extract row101_72 0 72 (by decide +kernel)) (consClaim (extract row103_74 0 75 (by decide +kernel)) (consClaim (extract row107_76 0 76 (by decide +kernel)) (consClaim (extract row109_76 1 77 (by decide +kernel)) (consClaim (extract row113_78 0 78 (by decide +kernel)) (consClaim (extract row127_82 0 85 (by decide +kernel)) (consClaim (extract row131_82 1 85 (by decide +kernel)) (consClaim (extract row137_84 1 87 (by decide +kernel)) (consClaim (extract row139_86 0 88 (by decide +kernel)) (consClaim (extract row149_88 1 92 (by decide +kernel)) (consClaim (extract row151_90 0 93 (by decide +kernel)) (consClaim (extract row157_92 0 95 (by decide +kernel)) (consClaim (extract row163_92 1 96 (by decide +kernel)) (consClaim (extract row167_94 1 99 (by decide +kernel)) (consClaim (extract row179_94 1 99 (by decide +kernel)) (consClaim (extract row173_96 1 102 (by decide +kernel)) (consClaim (extract row181_98 0 104 (by decide +kernel)) (consClaim (extract Strong327.FractionRows_1_98 0 105 (by decide +kernel)) (nilClaim)))))))))))))))))))))))) (
  nextLevel (consClaim (extract Strong327.LargerRows_73_65 0 65 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_79_69 0 69 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_83_70 0 70 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_89_72 0 72 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_97_74 0 74 (by decide +kernel)) (consClaim (extract row101_74 0 74 (by decide +kernel)) (consClaim (extract row103_76 0 76 (by decide +kernel)) (consClaim (extract row107_76 1 77 (by decide +kernel)) (consClaim (extract row109_78 0 78 (by decide +kernel)) (consClaim (extract row113_78 1 80 (by decide +kernel)) (consClaim (extract row127_84 0 86 (by decide +kernel)) (consClaim (extract row131_84 0 87 (by decide +kernel)) (consClaim (extract row137_86 0 88 (by decide +kernel)) (consClaim (extract row139_86 1 90 (by decide +kernel)) (consClaim (extract row149_90 0 93 (by decide +kernel)) (consClaim (extract row151_90 1 94 (by decide +kernel)) (consClaim (extract row157_92 1 96 (by decide +kernel)) (consClaim (extract row163_94 0 98 (by decide +kernel)) (consClaim (extract row167_96 0 100 (by decide +kernel)) (consClaim (extract row179_96 0 100 (by decide +kernel)) (consClaim (extract row173_98 0 104 (by decide +kernel)) (consClaim (extract row181_98 1 105 (by decide +kernel)) (consClaim (extract row191_100 0 106 (by decide +kernel)) (consClaim (extract row193_100 0 106 (by decide +kernel)) (consClaim (extract row199_100 0 108 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_1_101 0 110 (by decide +kernel)) (nilClaim))))))))))))))))))))))))))) (
  nextLevel (consClaim (extract Strong327.LargerRows_73_66 0 66 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_79_70 0 70 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_83_72 0 72 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_89_74 0 75 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_97_74 1 75 (by decide +kernel)) (consClaim (extract row101_74 1 75 (by decide +kernel)) (consClaim (extract row103_76 1 77 (by decide +kernel)) (consClaim (extract row107_78 0 78 (by decide +kernel)) (consClaim (extract row109_78 1 80 (by decide +kernel)) (consClaim (extract row113_80 0 81 (by decide +kernel)) (consClaim (extract row127_84 1 87 (by decide +kernel)) (consClaim (extract row131_86 0 88 (by decide +kernel)) (consClaim (extract row137_86 1 90 (by decide +kernel)) (consClaim (extract row139_88 0 91 (by decide +kernel)) (consClaim (extract row149_90 1 94 (by decide +kernel)) (consClaim (extract row151_92 0 95 (by decide +kernel)) (consClaim (extract row157_94 0 98 (by decide +kernel)) (consClaim (extract row163_94 1 99 (by decide +kernel)) (consClaim (extract row167_96 1 102 (by decide +kernel)) (consClaim (extract row179_96 1 102 (by decide +kernel)) (consClaim (extract row173_98 1 105 (by decide +kernel)) (consClaim (extract row181_100 0 108 (by decide +kernel)) (consClaim (extract row191_100 1 108 (by decide +kernel)) (consClaim (extract row193_100 1 108 (by decide +kernel)) (consClaim (extract row197_102 0 111 (by decide +kernel)) (consClaim (extract row199_102 0 111 (by decide +kernel)) (consClaim (extract Strong327.FractionRows_1_103 0 112 (by decide +kernel)) (nilClaim)))))))))))))))))))))))))))) (
  nextLevel (consClaim (extract Strong327.LargerRows_73_69 0 69 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_79_71 0 71 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_83_74 0 74 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_89_76 0 76 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_97_76 0 77 (by decide +kernel)) (consClaim (extract row101_76 0 77 (by decide +kernel)) (consClaim (extract row103_78 0 78 (by decide +kernel)) (consClaim (extract row107_78 1 80 (by decide +kernel)) (consClaim (extract row109_80 0 82 (by decide +kernel)) (consClaim (extract row113_80 1 82 (by decide +kernel)) (consClaim (extract row127_86 0 88 (by decide +kernel)) (consClaim (extract row131_86 1 90 (by decide +kernel)) (consClaim (extract row137_88 0 92 (by decide +kernel)) (consClaim (extract row139_88 1 92 (by decide +kernel)) (consClaim (extract row149_92 0 96 (by decide +kernel)) (consClaim (extract row151_92 1 96 (by decide +kernel)) (consClaim (extract row157_94 1 99 (by decide +kernel)) (consClaim (extract row163_96 0 100 (by decide +kernel)) (consClaim (extract row167_98 0 104 (by decide +kernel)) (consClaim (extract row179_98 0 104 (by decide +kernel)) (consClaim (extract row173_100 0 106 (by decide +kernel)) (consClaim (extract row181_102 0 110 (by decide +kernel)) (consClaim (extract row193_102 0 110 (by decide +kernel)) (consClaim (extract row191_102 0 111 (by decide +kernel)) (consClaim (extract row197_104 0 112 (by decide +kernel)) (consClaim (extract row199_104 0 112 (by decide +kernel)) (consClaim (extract Strong327.FractionRows_1_104 0 114 (by decide +kernel)) (nilClaim)))))))))))))))))))))))))))) (
  nextLevel (consClaim (extract Strong327.LargerRows_73_70 0 70 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_79_72 0 72 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_83_74 1 75 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_89_76 1 77 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_97_78 0 78 (by decide +kernel)) (consClaim (extract row101_78 0 78 (by decide +kernel)) (consClaim (extract row103_78 1 80 (by decide +kernel)) (consClaim (extract row107_80 0 81 (by decide +kernel)) (consClaim (extract row109_82 0 85 (by decide +kernel)) (consClaim (extract row113_82 0 85 (by decide +kernel)) (consClaim (extract row127_86 1 90 (by decide +kernel)) (consClaim (extract row131_88 0 91 (by decide +kernel)) (consClaim (extract row137_90 0 93 (by decide +kernel)) (consClaim (extract row139_90 0 93 (by decide +kernel)) (consClaim (extract row149_94 0 98 (by decide +kernel)) (consClaim (extract row151_94 0 98 (by decide +kernel)) (consClaim (extract row157_96 0 100 (by decide +kernel)) (consClaim (extract row163_96 1 102 (by decide +kernel)) (consClaim (extract row167_98 1 105 (by decide +kernel)) (consClaim (extract row179_98 1 105 (by decide +kernel)) (consClaim (extract row173_100 1 108 (by decide +kernel)) (consClaim (extract row181_102 1 111 (by decide +kernel)) (consClaim (extract row193_102 1 111 (by decide +kernel)) (consClaim (extract row191_104 0 112 (by decide +kernel)) (consClaim (extract row197_104 1 114 (by decide +kernel)) (consClaim (extract row199_104 1 114 (by decide +kernel)) (consClaim (extract row227_106 0 116 (by decide +kernel)) (consClaim (extract Strong327.FractionRows_1_107 0 117 (by decide +kernel)) (nilClaim))))))))))))))))))))))))))))) (
  nextLevel (consClaim (extract Strong327.LargerRows_73_71 0 71 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_79_74 0 74 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_83_76 0 77 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_89_78 0 78 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_97_78 1 80 (by decide +kernel)) (consClaim (extract row101_78 1 80 (by decide +kernel)) (consClaim (extract row103_80 0 81 (by decide +kernel)) (consClaim (extract row107_80 1 82 (by decide +kernel)) (consClaim (extract row109_84 0 86 (by decide +kernel)) (consClaim (extract row113_84 0 87 (by decide +kernel)) (consClaim (extract row127_88 0 92 (by decide +kernel)) (consClaim (extract row131_88 1 92 (by decide +kernel)) (consClaim (extract row137_90 1 94 (by decide +kernel)) (consClaim (extract row139_90 1 94 (by decide +kernel)) (consClaim (extract row149_94 1 99 (by decide +kernel)) (consClaim (extract row151_94 1 99 (by decide +kernel)) (consClaim (extract row157_96 1 102 (by decide +kernel)) (consClaim (extract row163_98 0 104 (by decide +kernel)) (consClaim (extract row167_100 0 106 (by decide +kernel)) (consClaim (extract row179_100 0 108 (by decide +kernel)) (consClaim (extract row173_102 0 110 (by decide +kernel)) (consClaim (extract row181_104 0 112 (by decide +kernel)) (consClaim (extract row193_104 0 112 (by decide +kernel)) (consClaim (extract row191_104 1 114 (by decide +kernel)) (consClaim (extract row197_106 0 115 (by decide +kernel)) (consClaim (extract row199_108 0 117 (by decide +kernel)) (consClaim (extract row211_108 0 118 (by decide +kernel)) (consClaim (extract row227_108 0 118 (by decide +kernel)) (consClaim (extract Strong327.FractionRows_1_110 0 120 (by decide +kernel)) (nilClaim)))))))))))))))))))))))))))))) (
  nextLevel (consClaim (extract Strong327.LargerRows_73_72 0 72 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_79_74 1 75 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_83_78 0 78 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_89_78 1 80 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_97_80 0 82 (by decide +kernel)) (consClaim (extract row101_80 0 82 (by decide +kernel)) (consClaim (extract row103_80 1 82 (by decide +kernel)) (consClaim (extract row107_82 0 84 (by decide +kernel)) (consClaim (extract row109_84 1 87 (by decide +kernel)) (consClaim (extract row113_86 0 88 (by decide +kernel)) (consClaim (extract row127_90 0 93 (by decide +kernel)) (consClaim (extract row131_90 0 93 (by decide +kernel)) (consClaim (extract row139_92 0 95 (by decide +kernel)) (consClaim (extract row137_92 0 96 (by decide +kernel)) (consClaim (extract row149_96 0 100 (by decide +kernel)) (consClaim (extract row151_96 0 100 (by decide +kernel)) (consClaim (extract row157_98 0 104 (by decide +kernel)) (consClaim (extract row163_98 1 105 (by decide +kernel)) (consClaim (extract row167_100 1 108 (by decide +kernel)) (consClaim (extract row179_102 0 110 (by decide +kernel)) (consClaim (extract row173_102 1 111 (by decide +kernel)) (consClaim (extract row181_104 1 114 (by decide +kernel)) (consClaim (extract row193_104 1 114 (by decide +kernel)) (consClaim (extract row191_106 0 116 (by decide +kernel)) (consClaim (extract row197_106 1 116 (by decide +kernel)) (consClaim (extract row199_108 1 118 (by decide +kernel)) (consClaim (extract row211_111 0 119 (by decide +kernel)) (consClaim (extract row227_111 0 120 (by decide +kernel)) (consClaim (extract row229_111 0 121 (by decide +kernel)) (consClaim (extract row233_111 0 121 (by decide +kernel)) (consClaim (extract row239_114 0 123 (by decide +kernel)) (consClaim (extract row241_114 0 124 (by decide +kernel)) (consClaim (extract row223_117 0 125 (by decide +kernel)) (consClaim (extract Strong327.FractionRows_1_116 0 126 (by decide +kernel)) (nilClaim))))))))))))))))))))))))))))))))))) (
  nextLevel (consClaim (extract Strong327.LargerRows_79_76 0 77 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_73_78 0 80 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_83_78 1 80 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_89_80 0 81 (by decide +kernel)) (consClaim (extract row101_82 0 84 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_97_82 0 85 (by decide +kernel)) (consClaim (extract row103_82 0 85 (by decide +kernel)) (consClaim (extract row107_82 1 85 (by decide +kernel)) (consClaim (extract row109_86 0 88 (by decide +kernel)) (consClaim (extract row113_86 1 90 (by decide +kernel)) (consClaim (extract row127_90 1 94 (by decide +kernel)) (consClaim (extract row131_90 1 94 (by decide +kernel)) (consClaim (extract row139_92 1 96 (by decide +kernel)) (consClaim (extract row137_94 0 98 (by decide +kernel)) (consClaim (extract row149_96 1 102 (by decide +kernel)) (consClaim (extract row151_96 1 102 (by decide +kernel)) (consClaim (extract row157_98 1 105 (by decide +kernel)) (consClaim (extract row163_100 0 106 (by decide +kernel)) (consClaim (extract row167_102 0 110 (by decide +kernel)) (consClaim (extract row179_102 1 111 (by decide +kernel)) (consClaim (extract row173_104 0 112 (by decide +kernel)) (consClaim (extract row181_108 0 118 (by decide +kernel)) (consClaim (extract row191_108 0 118 (by decide +kernel)) (consClaim (extract row193_108 0 118 (by decide +kernel)) (consClaim (extract row197_108 0 118 (by decide +kernel)) (consClaim (extract row199_111 0 120 (by decide +kernel)) (consClaim (extract row211_111 1 120 (by decide +kernel)) (consClaim (extract row227_111 1 121 (by decide +kernel)) (consClaim (extract row229_114 0 124 (by decide +kernel)) (consClaim (extract row233_114 0 124 (by decide +kernel)) (consClaim (extract row239_114 1 124 (by decide +kernel)) (consClaim (extract row223_117 1 126 (by decide +kernel)) (consClaim (extract row241_117 0 126 (by decide +kernel)) (consClaim (extract row251_120 0 129 (by decide +kernel)) (consClaim (extract Strong327.FractionRows_1_119 0 130 (by decide +kernel)) (nilClaim)))))))))))))))))))))))))))))))))))) (
  stopLevel))))))))))
end Strong327.Block1
