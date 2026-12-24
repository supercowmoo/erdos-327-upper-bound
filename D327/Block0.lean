module

public import D327.Extend
public import D327.RowSyntax
public import D327.FractionRows
public import D327.LargerRows

@[expose] public section

namespace Strong327.Block0
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option shiftLeft.threshold 2000001
private def row101_51C : Row.Cert := cliques% "51,50;16,48;8,24;40,10;7,42;21,28;4,12;14,35;2,6;3,15;30,20;5,45;36,18"
theorem row101_51 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 101 12 [51] := by
  apply Row.certified row101_51C ha
  decide +kernel
private def row101_52C : Row.Cert := cliques% "52,49;51,50;16,48;8,24;40,10;7,42;21,28;4,12;14,35;2,6;3,15;30,20;5,45;36,18"
theorem row101_52 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 101 13 [52] := by
  apply Row.certified row101_52C ha
  decide +kernel
private def row101_54C : Row.Cert := cliques% "53,48;52,49;51,50;47,54;8,24;40,10;7,42;21,28;4,12;14,35;2,6;3,15;30,20;5,45;36,18"
theorem row101_54 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 101 14 [54] := by
  apply Row.certified row101_54C ha
  decide +kernel
private def row101_55C : Row.Cert := cliques% "55,46;53,48;52,49;51,50;47,54;8,24;40,10;7,42;21,28;4,12;14,35;2,6;3,15;30,20;5,45;36,18"
theorem row101_55 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 101 15 [55] := by
  apply Row.certified row101_55C ha
  decide +kernel
private def row101_56C : Row.Cert := cliques% "47,54;46,55;52,49;7,42;21,28;4,12;14,35;2,6;3,15;16,48;50,51;24,40;10,30;20,5;8,56;45,36;18,9"
theorem row101_56 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 101 16 [56] := by
  apply Row.certified row101_56C ha
  decide +kernel
private def row101_57C : Row.Cert := cliques% "2,6;3,15;35,14;55,46;44,57;51,50;53,48;47,54;49,52;7,42;21,28;4,12;36,18;9,45;56,8;24,40;10,30;20,5"
theorem row101_57 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 101 17 [57] := by
  apply Row.certified row101_57C ha
  decide +kernel
private def row101_58C : Row.Cert := cliques% "2,6;3,15;35,14;16,48;44,57;52,49;46,55;47,54;7,42;21,28;4,12;58,43;51,50;36,18;9,45;56,8;24,40;10,30;20,5"
theorem row101_58 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 101 18 [58] := by
  apply Row.certified row101_58C ha
  decide +kernel
private def row101_60C : Row.Cert := cliques% "2,6;3,15;35,14;59,42;21,28;4,12;52,49;47,54;51,50;43,58;16,48;46,55;41,60;57,44;40,24;8,56;10,30;20,5;45,9;18,36"
theorem row101_60 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 101 19 [60] := by
  apply Row.certified row101_60C ha
  decide +kernel
private def row101_62C : Row.Cert := cliques% "62,39;61,40;59,42;21,28;4,12;14,35;58,43;57,44;55,46;53,48;24,8;56,45;9,18;36,60;5,20;52,49;51,50;47,54;2,6;3,15;30,10"
theorem row101_62 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 101 20 [62] := by
  apply Row.certified row101_62C ha
  decide +kernel
private def row101_63C : Row.Cert := cliques% "62,39;61,40;59,42;21,28;4,12;14,35;58,43;57,44;55,46;53,48;24,8;56,45;9,18;63,38;36,60;5,20;52,49;51,50;47,54;2,6;3,15;30,10"
theorem row101_63 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 101 21 [63] := by
  apply Row.certified row101_63C ha
  decide +kernel
private def row101_64C : Row.Cert := cliques% "64,37;62,39;61,40;59,42;21,28;4,12;14,35;58,43;57,44;55,46;53,48;24,8;56,45;9,18;63,38;36,60;5,20;52,49;51,50;47,54;2,6;3,15;30,10"
theorem row101_64 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 101 22 [64] := by
  apply Row.certified row101_64C ha
  decide +kernel
private def row101_65C : Row.Cert := cliques% "65,36;64,37;62,39;61,40;59,42;21,28;4,12;14,35;58,43;57,44;55,46;53,48;24,8;56,45;9,18;63,38;5,20;52,49;51,50;47,54;41,60;2,6;3,15;30,10"
theorem row101_65 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 101 23 [65] := by
  apply Row.certified row101_65C ha
  decide +kernel
private def row101_66C : Row.Cert := cliques% "65,36;64,37;62,39;61,40;59,42;21,28;4,12;14,35;58,43;57,44;53,48;24,8;56,45;9,18;63,38;5,20;52,49;51,50;47,54;46,55;41,60;33,66;2,6;3,15;30,10"
theorem row101_66 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 101 24 [66] := by
  apply Row.certified row101_66C ha
  decide +kernel
private def row101_67C : Row.Cert := cliques% "67,34;65,36;64,37;62,39;61,40;59,42;21,28;4,12;14,35;58,43;57,44;53,48;24,8;56,45;9,18;63,38;5,20;52,49;51,50;47,54;46,55;41,60;33,66;2,6;3,15;30,10"
theorem row101_67 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 101 25 [67] := by
  apply Row.certified row101_67C ha
  decide +kernel
private def row101_68C : Row.Cert := cliques% "68,33;67,34;65,36;64,37;62,39;61,40;59,42;21,28;4,12;14,35;58,43;57,44;53,48;24,8;56,45;9,18;63,38;5,20;52,49;51,50;47,54;46,55;41,60;22,66;2,6;3,15;30,10"
theorem row101_68 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 101 26 [68] := by
  apply Row.certified row101_68C ha
  decide +kernel
private def row103_52C : Row.Cert := cliques% "52,51;16,48;8,24;40,10;7,42;21,28;4,12;14,35;2,6;3,15;30,20;5,45;36,18"
theorem row103_52 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 103 12 [52] := by
  apply Row.certified row103_52C ha
  decide +kernel
private def row103_53C : Row.Cert := cliques% "53,50;52,51;16,48;8,24;40,10;7,42;21,28;4,12;14,35;2,6;3,15;30,20;5,45;36,18"
theorem row103_53 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 103 13 [53] := by
  apply Row.certified row103_53C ha
  decide +kernel
private def row103_54C : Row.Cert := cliques% "53,50;52,51;49,54;16,48;8,24;40,10;7,42;21,28;4,12;14,35;2,6;3,15;30,20;5,45;36,18"
theorem row103_54 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 103 14 [54] := by
  apply Row.certified row103_54C ha
  decide +kernel
private def row103_56C : Row.Cert := cliques% "55,48;53,50;52,51;49,54;47,56;8,24;40,10;7,42;21,28;4,12;14,35;2,6;3,15;30,20;5,45;36,18"
theorem row103_56 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 103 15 [56] := by
  apply Row.certified row103_56C ha
  decide +kernel
private def row103_57C : Row.Cert := cliques% "57,46;55,48;53,50;52,51;49,54;47,56;8,24;40,10;7,42;21,28;4,12;14,35;2,6;3,15;30,20;5,45;36,18"
theorem row103_57 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 103 16 [57] := by
  apply Row.certified row103_57C ha
  decide +kernel
private def row103_59C : Row.Cert := cliques% "59,44;58,45;9,18;36,12;4,28;21,42;14,35;5,20;57,46;55,48;53,50;52,51;49,54;47,56;8,24;40,10;2,6;30,15"
theorem row103_59 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 103 17 [59] := by
  apply Row.certified row103_59C ha
  decide +kernel
private def row103_60C : Row.Cert := cliques% "59,44;58,45;9,18;5,20;57,46;55,48;53,50;52,51;49,54;47,56;8,24;43,60;40,10;36,12;4,28;21,42;14,35;2,6;30,15"
theorem row103_60 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 103 18 [60] := by
  apply Row.certified row103_60C ha
  decide +kernel
private def row103_62C : Row.Cert := cliques% "62,41;61,42;21,28;4,12;14,35;59,44;58,45;9,18;36,60;5,20;57,46;55,48;53,50;52,51;49,54;47,56;8,24;40,10;2,6;30,15"
theorem row103_62 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 103 19 [62] := by
  apply Row.certified row103_62C ha
  decide +kernel
private def row103_63C : Row.Cert := cliques% "62,41;61,42;21,28;4,12;14,35;59,44;58,45;9,18;63,40;36,60;5,20;57,46;55,48;24,8;56,47;53,50;52,51;49,54;2,6;3,15;30,10"
theorem row103_63 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 103 20 [63] := by
  apply Row.certified row103_63C ha
  decide +kernel
private def row103_64C : Row.Cert := cliques% "64,39;62,41;61,42;21,28;4,12;14,35;59,44;58,45;9,18;63,40;36,60;5,20;57,46;55,48;24,8;56,47;53,50;52,51;49,54;2,6;3,15;30,10"
theorem row103_64 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 103 21 [64] := by
  apply Row.certified row103_64C ha
  decide +kernel
private def row103_65C : Row.Cert := cliques% "65,38;64,39;62,41;61,42;21,28;4,12;14,35;59,44;58,45;9,18;63,40;36,60;5,20;57,46;55,48;24,8;56,47;53,50;52,51;49,54;2,6;3,15;30,10"
theorem row103_65 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 103 22 [65] := by
  apply Row.certified row103_65C ha
  decide +kernel
private def row103_66C : Row.Cert := cliques% "65,38;64,39;62,41;61,42;21,28;4,12;14,35;59,44;58,45;9,18;63,40;36,60;5,20;57,46;53,50;52,51;49,54;47,56;8,24;37,66;55,48;2,6;3,15;30,10"
theorem row103_66 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 103 23 [66] := by
  apply Row.certified row103_66C ha
  decide +kernel
private def row103_67C : Row.Cert := cliques% "67,36;65,38;64,39;62,41;61,42;21,28;4,12;14,35;59,44;58,45;9,18;63,40;5,20;57,46;53,50;52,51;49,54;47,56;8,24;43,60;37,66;55,48;2,6;3,15;30,10"
theorem row103_67 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 103 24 [67] := by
  apply Row.certified row103_67C ha
  decide +kernel
private def row103_69C : Row.Cert := cliques% "69,34;68,35;14,42;21,28;4,12;67,36;65,38;64,39;62,41;59,44;58,45;9,18;63,40;5,20;57,46;53,50;52,51;49,54;47,56;8,24;43,60;37,66;55,48;2,6;3,15;30,10"
theorem row103_69 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 103 25 [69] := by
  apply Row.certified row103_69C ha
  decide +kernel
private def row103_70C : Row.Cert := cliques% "69,34;68,35;14,42;21,28;4,12;67,36;65,38;64,39;62,41;59,44;58,45;9,18;63,40;5,20;57,46;53,50;52,51;49,54;47,56;8,24;43,60;37,66;55,48;33,70;2,6;3,15;30,10"
theorem row103_70 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 103 26 [70] := by
  apply Row.certified row103_70C ha
  decide +kernel
private def row107_55C : Row.Cert := cliques% "55,52;53,54;16,48;8,24;40,10;7,42;21,28;4,12;14,35;2,6;3,15;30,20;5,45;36,18"
theorem row107_55 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 107 13 [55] := by
  apply Row.certified row107_55C ha
  decide +kernel
private def row107_56C : Row.Cert := cliques% "55,52;53,54;51,56;8,24;48,16;40,10;7,42;21,28;4,12;14,35;2,6;3,15;30,20;5,45;36,18"
theorem row107_56 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 107 14 [56] := by
  apply Row.certified row107_56C ha
  decide +kernel
private def row107_57C : Row.Cert := cliques% "57,50;55,52;53,54;51,56;8,24;48,16;40,10;7,42;21,28;4,12;14,35;2,6;3,15;30,20;5,45;36,18"
theorem row107_57 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 107 15 [57] := by
  apply Row.certified row107_57C ha
  decide +kernel
private def row107_58C : Row.Cert := cliques% "58,49;57,50;55,52;53,54;51,56;8,24;48,16;40,10;7,42;21,28;4,12;14,35;2,6;3,15;30,20;5,45;36,18"
theorem row107_58 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 107 16 [58] := by
  apply Row.certified row107_58C ha
  decide +kernel
private def row107_60C : Row.Cert := cliques% "59,48;58,49;57,50;55,52;53,54;51,56;8,24;47,60;40,10;7,42;21,28;4,12;14,35;2,6;3,15;30,20;5,45;36,18"
theorem row107_60 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 107 17 [60] := by
  apply Row.certified row107_60C ha
  decide +kernel
private def row107_61C : Row.Cert := cliques% "61,46;59,48;58,49;57,50;55,52;53,54;51,56;8,24;47,60;40,10;7,42;21,28;4,12;14,35;2,6;3,15;30,20;5,45;36,18"
theorem row107_61 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 107 18 [61] := by
  apply Row.certified row107_61C ha
  decide +kernel
private def row107_63C : Row.Cert := cliques% "62,45;9,18;5,20;61,46;59,48;58,49;57,50;55,52;53,54;51,56;8,24;47,60;40,10;36,12;4,28;21,42;14,35;63,44;2,6;30,15"
theorem row107_63 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 107 19 [63] := by
  apply Row.certified row107_63C ha
  decide +kernel
private def row107_64C : Row.Cert := cliques% "64,43;62,45;9,18;5,20;61,46;59,48;58,49;57,50;55,52;53,54;51,56;8,24;47,60;40,10;36,12;4,28;21,42;14,35;63,44;2,6;30,15"
theorem row107_64 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 107 20 [64] := by
  apply Row.certified row107_64C ha
  decide +kernel
private def row107_66C : Row.Cert := cliques% "65,42;21,28;4,12;14,35;64,43;62,45;9,18;63,44;36,60;5,20;61,46;59,48;58,49;57,50;53,54;52,55;51,56;8,24;40,10;41,66;2,6;30,15"
theorem row107_66 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 107 21 [66] := by
  apply Row.certified row107_66C ha
  decide +kernel
private def row107_67C : Row.Cert := cliques% "67,40;65,42;21,28;4,12;14,35;64,43;62,45;9,18;63,44;36,60;5,20;61,46;59,48;24,8;56,51;58,49;57,50;53,54;52,55;41,66;2,6;3,15;30,10"
theorem row107_67 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 107 22 [67] := by
  apply Row.certified row107_67C ha
  decide +kernel
private def row107_68C : Row.Cert := cliques% "68,39;67,40;65,42;21,28;4,12;14,35;64,43;62,45;9,18;63,44;36,60;5,20;61,46;59,48;24,8;56,51;58,49;57,50;53,54;52,55;41,66;2,6;3,15;30,10"
theorem row107_68 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 107 23 [68] := by
  apply Row.certified row107_68C ha
  decide +kernel
private def row107_69C : Row.Cert := cliques% "69,38;68,39;67,40;65,42;21,28;4,12;14,35;64,43;62,45;9,18;63,44;36,60;5,20;61,46;59,48;24,8;56,51;58,49;57,50;53,54;52,55;41,66;2,6;3,15;30,10"
theorem row107_69 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 107 24 [69] := by
  apply Row.certified row107_69C ha
  decide +kernel
private def row107_70C : Row.Cert := cliques% "69,38;68,39;67,40;65,42;21,28;4,12;14,35;64,43;62,45;9,18;63,44;36,60;5,20;61,46;59,48;24,8;56,51;58,49;57,50;53,54;52,55;41,66;37,70;2,6;3,15;30,10"
theorem row107_70 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 107 25 [70] := by
  apply Row.certified row107_70C ha
  decide +kernel
private def row107_71C : Row.Cert := cliques% "71,36;69,38;68,39;67,40;65,42;21,28;4,12;14,35;64,43;62,45;9,18;63,44;5,20;61,46;59,48;24,8;56,51;58,49;57,50;53,54;52,55;47,60;41,66;37,70;2,6;3,15;30,10"
theorem row107_71 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 107 26 [71] := by
  apply Row.certified row107_71C ha
  decide +kernel
private def row109_57C : Row.Cert := cliques% "57,52;55,54;53,56;8,24;48,16;40,10;7,42;21,28;4,12;14,35;2,6;3,15;30,20;5,45;36,18"
theorem row109_57 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 109 14 [57] := by
  apply Row.certified row109_57C ha
  decide +kernel
private def row109_58C : Row.Cert := cliques% "58,51;57,52;55,54;53,56;8,24;48,16;40,10;7,42;21,28;4,12;14,35;2,6;3,15;30,20;5,45;36,18"
theorem row109_58 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 109 15 [58] := by
  apply Row.certified row109_58C ha
  decide +kernel
private def row109_59C : Row.Cert := cliques% "59,50;58,51;57,52;55,54;53,56;8,24;48,16;40,10;7,42;21,28;4,12;14,35;2,6;3,15;30,20;5,45;36,18"
theorem row109_59 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 109 16 [59] := by
  apply Row.certified row109_59C ha
  decide +kernel
private def row109_60C : Row.Cert := cliques% "59,50;58,51;57,52;55,54;53,56;8,24;48,16;49,60;40,10;7,42;21,28;4,12;14,35;2,6;3,15;30,20;5,45;36,18"
theorem row109_60 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 109 17 [60] := by
  apply Row.certified row109_60C ha
  decide +kernel
private def row109_62C : Row.Cert := cliques% "62,47;61,48;59,50;58,51;57,52;55,54;53,56;8,24;49,60;40,10;7,42;21,28;4,12;14,35;2,6;3,15;30,20;5,45;36,18"
theorem row109_62 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 109 18 [62] := by
  apply Row.certified row109_62C ha
  decide +kernel
private def row109_63C : Row.Cert := cliques% "62,47;61,48;59,50;58,51;57,52;55,54;53,56;8,24;49,60;40,10;46,63;7,42;21,28;4,12;14,35;2,6;3,15;30,20;5,45;36,18"
theorem row109_63 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 109 19 [63] := by
  apply Row.certified row109_63C ha
  decide +kernel
private def row109_65C : Row.Cert := cliques% "65,44;64,45;9,18;5,20;62,47;61,48;59,50;58,51;57,52;55,54;53,56;8,24;49,60;40,10;36,12;4,28;21,42;14,35;63,46;2,6;30,15"
theorem row109_65 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 109 20 [65] := by
  apply Row.certified row109_65C ha
  decide +kernel
private def row109_66C : Row.Cert := cliques% "65,44;64,45;9,18;5,20;62,47;61,48;59,50;58,51;57,52;53,56;8,24;49,60;40,10;36,12;4,28;21,42;14,35;63,46;43,66;55,54;2,6;30,15"
theorem row109_66 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 109 21 [66] := by
  apply Row.certified row109_66C ha
  decide +kernel
private def row109_68C : Row.Cert := cliques% "68,41;67,42;21,28;4,12;14,35;65,44;64,45;9,18;63,46;36,60;5,20;62,47;61,48;59,50;58,51;57,52;53,56;8,24;40,10;43,66;55,54;2,6;30,15"
theorem row109_68 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 109 22 [68] := by
  apply Row.certified row109_68C ha
  decide +kernel
private def row109_69C : Row.Cert := cliques% "69,40;68,41;67,42;21,28;4,12;14,35;65,44;64,45;9,18;63,46;36,60;5,20;62,47;61,48;24,8;56,53;59,50;58,51;57,52;43,66;55,54;2,6;3,15;30,10"
theorem row109_69 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 109 23 [69] := by
  apply Row.certified row109_69C ha
  decide +kernel
private def row109_70C : Row.Cert := cliques% "69,40;68,41;67,42;21,28;4,12;14,35;65,44;64,45;9,18;63,46;36,60;5,20;62,47;61,48;24,8;56,53;59,50;58,51;57,52;43,66;55,54;39,70;2,6;3,15;30,10"
theorem row109_70 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 109 24 [70] := by
  apply Row.certified row109_70C ha
  decide +kernel
private def row109_71C : Row.Cert := cliques% "71,38;69,40;68,41;67,42;21,28;4,12;14,35;65,44;64,45;9,18;63,46;36,60;5,20;62,47;61,48;24,8;56,53;59,50;58,51;57,52;43,66;55,54;39,70;2,6;3,15;30,10"
theorem row109_71 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 109 25 [71] := by
  apply Row.certified row109_71C ha
  decide +kernel
private def row109_72C : Row.Cert := cliques% "71,38;69,40;68,41;67,42;21,28;4,12;14,35;65,44;64,45;5,20;62,47;61,48;59,50;58,51;57,52;53,56;8,24;49,60;46,63;43,66;55,54;39,70;37,72;36,18;2,6;3,15;30,10"
theorem row109_72 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 109 26 [72] := by
  apply Row.certified row109_72C ha
  decide +kernel
private def row113_58C : Row.Cert := cliques% "58,55;57,56;8,24;48,16;40,10;27,54;7,42;21,28;4,12;14,35;2,6;3,15;30,20;5,45;36,18"
theorem row113_58 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 113 14 [58] := by
  apply Row.certified row113_58C ha
  decide +kernel
private def row113_60C : Row.Cert := cliques% "59,54;58,55;57,56;8,24;48,16;53,60;40,10;7,42;21,28;4,12;14,35;2,6;3,15;30,20;5,45;36,18"
theorem row113_60 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 113 15 [60] := by
  apply Row.certified row113_60C ha
  decide +kernel
private def row113_61C : Row.Cert := cliques% "61,52;59,54;58,55;57,56;8,24;48,16;53,60;40,10;7,42;21,28;4,12;14,35;2,6;3,15;30,20;5,45;36,18"
theorem row113_61 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 113 16 [61] := by
  apply Row.certified row113_61C ha
  decide +kernel
private def row113_62C : Row.Cert := cliques% "62,51;61,52;59,54;58,55;57,56;8,24;48,16;53,60;40,10;7,42;21,28;4,12;14,35;2,6;3,15;30,20;5,45;36,18"
theorem row113_62 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 113 17 [62] := by
  apply Row.certified row113_62C ha
  decide +kernel
private def row113_63C : Row.Cert := cliques% "62,51;61,52;59,54;58,55;57,56;8,24;48,16;53,60;40,10;50,63;7,42;21,28;4,12;14,35;2,6;3,15;30,20;5,45;36,18"
theorem row113_63 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 113 18 [63] := by
  apply Row.certified row113_63C ha
  decide +kernel
private def row113_64C : Row.Cert := cliques% "64,49;62,51;61,52;59,54;58,55;57,56;8,24;48,16;53,60;40,10;50,63;7,42;21,28;4,12;14,35;2,6;3,15;30,20;5,45;36,18"
theorem row113_64 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 113 19 [64] := by
  apply Row.certified row113_64C ha
  decide +kernel
private def row113_66C : Row.Cert := cliques% "65,48;64,49;62,51;61,52;59,54;58,55;57,56;8,24;53,60;40,10;50,63;47,66;7,42;21,28;4,12;14,35;2,6;3,15;30,20;5,45;36,18"
theorem row113_66 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 113 20 [66] := by
  apply Row.certified row113_66C ha
  decide +kernel
private def row113_67C : Row.Cert := cliques% "67,46;65,48;64,49;62,51;61,52;59,54;58,55;57,56;8,24;53,60;40,10;50,63;47,66;7,42;21,28;4,12;14,35;2,6;3,15;30,20;5,45;36,18"
theorem row113_67 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 113 21 [67] := by
  apply Row.certified row113_67C ha
  decide +kernel
private def row113_69C : Row.Cert := cliques% "69,44;68,45;9,18;5,20;67,46;65,48;64,49;62,51;61,52;59,54;58,55;57,56;8,24;53,60;40,10;36,12;4,28;21,42;14,35;63,50;47,66;2,6;30,15"
theorem row113_69 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 113 22 [69] := by
  apply Row.certified row113_69C ha
  decide +kernel
private def row113_70C : Row.Cert := cliques% "69,44;68,45;9,18;5,20;67,46;65,48;64,49;62,51;61,52;59,54;58,55;57,56;8,24;53,60;40,10;36,12;4,28;21,42;14,35;63,50;47,66;43,70;2,6;30,15"
theorem row113_70 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 113 23 [70] := by
  apply Row.certified row113_70C ha
  decide +kernel
private def row113_72C : Row.Cert := cliques% "71,42;21,28;4,12;14,35;69,44;68,45;5,20;67,46;65,48;64,49;62,51;61,52;59,54;58,55;57,56;8,24;53,60;40,10;50,63;47,66;43,70;41,72;36,18;2,6;30,15"
theorem row113_72 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 113 24 [72] := by
  apply Row.certified row113_72C ha
  decide +kernel
private def row113_74C : Row.Cert := cliques% "74,39;71,42;21,28;4,12;14,35;69,44;68,45;5,20;67,46;65,48;64,49;62,51;61,52;59,54;58,55;57,56;8,24;53,60;40,10;47,66;43,70;41,72;36,18;63,50;38,75;2,6;30,15"
theorem row113_74 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 113 25 [74, 75] := by
  apply Row.certified row113_74C ha
  decide +kernel
private def row127_65C : Row.Cert := cliques% "65,62;64,63;27,54;16,48;7,42;56,8;21,28;4,12;24,40;14,35;2,6;3,15;10,30;60,20;5,45;36,18"
theorem row127_65 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 127 15 [65] := by
  apply Row.certified row127_65C ha
  decide +kernel
private def row127_66C : Row.Cert := cliques% "65,62;64,63;61,66;27,54;16,48;7,42;56,8;21,28;4,12;24,40;14,35;2,6;3,15;10,30;60,20;5,45;36,18"
theorem row127_66 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 127 16 [66] := by
  apply Row.certified row127_66C ha
  decide +kernel
private def row127_67C : Row.Cert := cliques% "67,60;65,62;64,63;61,66;27,54;16,48;7,42;56,8;21,28;4,12;24,40;14,35;2,6;3,15;10,30;20,5;45,9;18,36"
theorem row127_67 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 127 17 [67] := by
  apply Row.certified row127_67C ha
  decide +kernel
private def row127_68C : Row.Cert := cliques% "68,59;67,60;65,62;64,63;61,66;27,54;16,48;7,42;56,8;21,28;4,12;24,40;14,35;2,6;3,15;10,30;20,5;45,9;18,36"
theorem row127_68 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 127 18 [68] := by
  apply Row.certified row127_68C ha
  decide +kernel
private def row127_69C : Row.Cert := cliques% "69,58;68,59;67,60;65,62;64,63;61,66;27,54;16,48;7,42;56,8;21,28;4,12;24,40;14,35;2,6;3,15;10,30;20,5;45,9;18,36"
theorem row127_69 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 127 19 [69] := by
  apply Row.certified row127_69C ha
  decide +kernel
private def row127_70C : Row.Cert := cliques% "69,58;68,59;67,60;65,62;64,63;61,66;57,70;27,54;16,48;7,42;56,8;21,28;4,12;24,40;14,35;2,6;3,15;10,30;20,5;45,9;18,36"
theorem row127_70 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 127 20 [70] := by
  apply Row.certified row127_70C ha
  decide +kernel
private def row127_72C : Row.Cert := cliques% "71,56;8,24;48,16;69,58;68,59;67,60;40,10;65,62;64,63;61,66;55,72;57,70;27,54;7,42;21,28;4,12;14,35;2,6;3,15;30,20;5,45;36,18"
theorem row127_72 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 127 21 [72] := by
  apply Row.certified row127_72C ha
  decide +kernel
private def row127_74C : Row.Cert := cliques% "74,53;71,56;8,24;48,16;69,58;68,59;67,60;40,10;65,62;64,63;61,66;55,72;57,70;52,75;27,54;7,42;21,28;4,12;14,35;2,6;3,15;30,20;5,45;36,18"
theorem row127_74 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 127 22 [74, 75] := by
  apply Row.certified row127_74C ha
  decide +kernel
private def row127_76C : Row.Cert := cliques% "76,51;74,53;71,56;8,24;48,16;69,58;68,59;67,60;40,10;65,62;64,63;61,66;55,72;57,70;52,75;50,77;27,54;7,42;21,28;4,12;14,35;2,6;3,15;30,20;5,45;36,18"
theorem row127_76 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 127 24 [76, 77] := by
  apply Row.certified row127_76C ha
  decide +kernel
private def row127_78C : Row.Cert := cliques% "76,51;74,53;71,56;8,24;69,58;68,59;67,60;40,10;65,62;64,63;61,66;55,72;57,70;52,75;50,77;49,78;47,80;48,16;27,54;7,42;21,28;4,12;14,35;2,6;3,15;30,20;5,45;36,18"
theorem row127_78 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 127 26 [78, 80] := by
  apply Row.certified row127_78C ha
  decide +kernel
private def row131_67C : Row.Cert := cliques% "67,64;65,66;27,54;16,48;7,42;56,8;21,28;4,12;24,40;14,35;63,18;9,45;36,60;5,20;2,6;3,15;30,10"
theorem row131_67 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 131 16 [67] := by
  apply Row.certified row131_67C ha
  decide +kernel
private def row131_69C : Row.Cert := cliques% "69,62;68,63;67,64;65,66;27,54;16,48;7,42;56,8;21,28;4,12;24,40;14,35;2,6;3,15;10,30;60,20;5,45;36,18"
theorem row131_69 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 131 17 [69] := by
  apply Row.certified row131_69C ha
  decide +kernel
private def row131_70C : Row.Cert := cliques% "69,62;68,63;67,64;65,66;61,70;27,54;16,48;7,42;56,8;21,28;4,12;24,40;14,35;2,6;3,15;10,30;60,20;5,45;36,18"
theorem row131_70 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 131 18 [70] := by
  apply Row.certified row131_70C ha
  decide +kernel
private def row131_71C : Row.Cert := cliques% "71,60;69,62;68,63;67,64;65,66;61,70;27,54;16,48;7,42;56,8;21,28;4,12;24,40;14,35;2,6;3,15;10,30;20,5;45,9;18,36"
theorem row131_71 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 131 19 [71] := by
  apply Row.certified row131_71C ha
  decide +kernel
private def row131_72C : Row.Cert := cliques% "71,60;69,62;68,63;67,64;65,66;61,70;59,72;27,54;16,48;7,42;56,8;21,28;4,12;24,40;14,35;2,6;3,15;10,30;20,5;45,9;18,36"
theorem row131_72 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 131 20 [72] := by
  apply Row.certified row131_72C ha
  decide +kernel
private def row131_74C : Row.Cert := cliques% "74,57;71,60;69,62;68,63;67,64;65,66;61,70;59,72;50,75;27,54;16,48;7,42;56,8;21,28;4,12;24,40;14,35;2,6;3,15;10,30;20,5;45,9;18,36"
theorem row131_74 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 131 21 [74, 75] := by
  apply Row.certified row131_74C ha
  decide +kernel
private def row131_76C : Row.Cert := cliques% "76,55;74,57;71,60;69,62;68,63;67,64;65,66;61,70;59,72;50,75;44,77;27,54;16,48;7,42;56,8;21,28;4,12;24,40;14,35;2,6;3,15;10,30;20,5;45,9;18,36"
theorem row131_76 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 131 23 [76, 77] := by
  apply Row.certified row131_76C ha
  decide +kernel
private def row131_78C : Row.Cert := cliques% "76,55;74,57;71,60;69,62;68,63;67,64;65,66;61,70;59,72;53,78;51,80;50,75;44,77;27,54;16,48;7,42;56,8;21,28;4,12;24,40;14,35;2,6;3,15;10,30;20,5;45,9;18,36"
theorem row131_78 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 131 25 [78, 80] := by
  apply Row.certified row131_78C ha
  decide +kernel
private def row137_69C : Row.Cert := cliques% "69,68;55,66;27,54;16,48;7,42;56,8;21,28;4,12;24,40;14,35;63,18;9,45;36,60;5,20;2,6;3,15;30,10"
theorem row137_69 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 137 16 [69] := by
  apply Row.certified row137_69C ha
  decide +kernel
private def row137_70C : Row.Cert := cliques% "69,68;67,70;55,66;27,54;16,48;7,42;56,8;21,28;4,12;24,40;14,35;63,18;9,45;36,60;5,20;2,6;3,15;30,10"
theorem row137_70 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 137 17 [70] := by
  apply Row.certified row137_70C ha
  decide +kernel
private def row137_72C : Row.Cert := cliques% "71,66;69,68;67,70;65,72;27,54;16,48;7,42;56,8;21,28;4,12;24,40;14,35;63,18;9,45;36,60;5,20;2,6;3,15;30,10"
theorem row137_72 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 137 18 [72] := by
  apply Row.certified row137_72C ha
  decide +kernel
private def row137_74C : Row.Cert := cliques% "74,63;71,66;69,68;67,70;65,72;62,75;27,54;16,48;7,42;56,8;21,28;4,12;24,40;14,35;2,6;3,15;10,30;60,20;5,45;36,18"
theorem row137_74 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 137 19 [75] := by
  apply Row.certified row137_74C ha
  decide +kernel
private def row137_76C : Row.Cert := cliques% "76,61;74,63;71,66;69,68;67,70;65,72;62,75;44,77;27,54;16,48;7,42;56,8;21,28;4,12;24,40;14,35;2,6;3,15;10,30;60,20;5,45;36,18"
theorem row137_76 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 137 20 [76, 77] := by
  apply Row.certified row137_76C ha
  decide +kernel
private def row137_78C : Row.Cert := cliques% "76,61;74,63;71,66;69,68;67,70;65,72;62,75;59,78;57,80;44,77;27,54;16,48;7,42;56,8;21,28;4,12;24,40;14,35;2,6;3,15;10,30;60,20;5,45;36,18"
theorem row137_78 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 137 22 [78, 80] := by
  apply Row.certified row137_78C ha
  decide +kernel
private def row137_80C : Row.Cert := cliques% "82,55;81,56;8,24;76,61;74,63;71,66;69,68;67,70;65,72;62,75;59,78;57,80;48,16;44,77;27,54;7,42;21,28;4,12;14,35;2,6;3,15;10,40;18,9;36,45;5,20;60,30"
theorem row137_80 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 137 24 [81, 82] := by
  apply Row.certified row137_80C ha
  decide +kernel
private def row137_82C : Row.Cert := cliques% "85,52;82,55;81,56;8,24;76,61;74,63;71,66;69,68;67,70;65,72;62,75;59,78;57,80;48,16;53,84;44,77;27,54;7,42;21,28;4,12;14,35;2,6;3,15;10,40;18,9;36,45;5,20;60,30"
theorem row137_82 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 137 26 [84, 85] := by
  apply Row.certified row137_82C ha
  decide +kernel
private def row139_70C : Row.Cert := cliques% "69,70;55,66;27,54;16,48;7,42;56,8;21,28;4,12;24,40;14,35;63,18;9,45;36,60;5,20;2,6;3,15;30,10"
theorem row139_70 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 139 16 [70] := by
  apply Row.certified row139_70C ha
  decide +kernel
private def row139_71C : Row.Cert := cliques% "71,68;69,70;55,66;27,54;16,48;7,42;56,8;21,28;4,12;24,40;14,35;63,18;9,45;36,60;5,20;2,6;3,15;30,10"
theorem row139_71 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 139 17 [71] := by
  apply Row.certified row139_71C ha
  decide +kernel
private def row139_72C : Row.Cert := cliques% "71,68;69,70;67,72;55,66;27,54;16,48;7,42;56,8;21,28;4,12;24,40;14,35;63,18;9,45;36,60;5,20;2,6;3,15;30,10"
theorem row139_72 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 139 18 [72] := by
  apply Row.certified row139_72C ha
  decide +kernel
private def row139_74C : Row.Cert := cliques% "74,65;71,68;69,70;67,72;64,75;55,66;27,54;16,48;7,42;56,8;21,28;4,12;24,40;14,35;63,18;9,45;36,60;5,20;2,6;3,15;30,10"
theorem row139_74 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 139 19 [74, 75] := by
  apply Row.certified row139_74C ha
  decide +kernel
private def row139_76C : Row.Cert := cliques% "76,63;74,65;71,68;69,70;67,72;64,75;62,77;55,66;27,54;16,48;7,42;56,8;21,28;4,12;24,40;14,35;2,6;3,15;10,30;60,20;5,45;36,18"
theorem row139_76 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 139 21 [77] := by
  apply Row.certified row139_76C ha
  decide +kernel
private def row139_78C : Row.Cert := cliques% "76,63;74,65;71,68;69,70;67,72;64,75;62,77;61,78;59,80;55,66;27,54;16,48;7,42;56,8;21,28;4,12;24,40;14,35;2,6;3,15;10,30;60,20;5,45;36,18"
theorem row139_78 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 139 22 [78, 80] := by
  apply Row.certified row139_78C ha
  decide +kernel
private def row139_80C : Row.Cert := cliques% "82,57;81,58;76,63;74,65;71,68;69,70;67,72;64,75;62,77;61,78;59,80;55,66;27,54;16,48;7,42;56,8;21,28;4,12;24,40;14,35;2,6;3,15;10,30;60,20;5,45;36,18"
theorem row139_80 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 139 24 [81, 82] := by
  apply Row.certified row139_80C ha
  decide +kernel
private def row139_82C : Row.Cert := cliques% "85,54;82,57;81,58;76,63;74,65;71,68;69,70;67,72;64,75;62,77;61,78;59,80;33,66;55,84;16,48;7,42;56,8;21,28;4,12;24,40;14,35;2,6;3,15;10,30;60,20;5,45;36,18"
theorem row139_82 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 139 26 [85] := by
  apply Row.certified row139_82C ha
  decide +kernel
private def row149_78C : Row.Cert := cliques% "16,48;44,77;50,75;27,54;69,80;26,78;22,66;2,6;3,15;7,42;21,28;70,30;10,40;4,12;14,35;63,18;9,45;5,20;60,36;72,56;8,24"
theorem row149_78 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 149 20 [80] := by
  apply Row.certified row149_78C ha
  decide +kernel
private def row149_80C : Row.Cert := cliques% "67,82;55,66;71,78;69,80;2,6;3,15;44,77;7,42;21,28;70,30;10,40;4,12;14,35;63,18;54,27;74,75;68,81;16,48;24,8;56,72;9,45;36,60;20,5"
theorem row149_80 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 149 21 [81, 82] := by
  apply Row.certified row149_80C ha
  decide +kernel
private def row149_82C : Row.Cert := cliques% "69,80;71,78;50,75;22,66;82,67;27,54;2,6;3,15;64,85;81,68;7,42;44,77;21,28;70,30;10,40;4,12;16,48;65,84;14,35;63,18;9,45;5,20;60,36;72,24;8,56"
theorem row149_82 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 149 23 [84, 85] := by
  apply Row.certified row149_82C ha
  decide +kernel
private def row149_84C : Row.Cert := cliques% "87,62;86,63;85,64;82,67;81,68;74,75;71,78;69,80;65,84;55,66;44,77;27,54;16,48;7,42;21,28;70,30;4,12;14,35;2,6;3,15;10,40;60,20;5,45;36,18;9,72;56,8"
theorem row149_84 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 149 25 [87] := by
  apply Row.certified row149_84C ha
  decide +kernel
private def row149_86C : Row.Cert := cliques% "87,62;86,63;85,64;82,67;81,68;74,75;71,78;69,80;65,84;61,88;33,66;59,90;44,77;27,54;16,48;7,42;21,28;70,30;4,12;14,35;2,6;3,15;10,40;60,20;5,45;36,18;9,72;56,8"
theorem row149_86 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 149 26 [88, 90] := by
  apply Row.certified row149_86C ha
  decide +kernel
private def row151_78C : Row.Cert := cliques% "26,78;16,48;44,77;22,66;2,6;3,15;76,75;27,54;71,80;7,42;21,28;70,30;10,40;4,12;14,35;63,18;9,45;5,20;60,36;72,56;8,24"
theorem row151_78 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 151 20 [80] := by
  apply Row.certified row151_78C ha
  decide +kernel
private def row151_80C : Row.Cert := cliques% "82,69;81,70;76,75;74,77;71,80;55,66;39,78;27,54;16,48;7,42;21,28;4,12;14,35;63,18;2,6;3,15;10,40;24,8;56,72;9,45;36,60;30,20"
theorem row151_80 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 151 21 [82] := by
  apply Row.certified row151_80C ha
  decide +kernel
private def row151_82C : Row.Cert := cliques% "85,66;82,69;81,70;76,75;74,77;71,80;67,84;39,78;27,54;16,48;7,42;21,28;4,12;14,35;63,18;2,6;3,15;10,40;24,8;56,72;9,45;36,60;30,20"
theorem row151_82 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 151 22 [85] := by
  apply Row.certified row151_82C ha
  decide +kernel
private def row151_84C : Row.Cert := cliques% "87,64;86,65;85,66;82,69;81,70;76,75;74,77;71,80;67,84;39,78;27,54;16,48;7,42;21,28;4,12;14,35;63,18;2,6;3,15;10,40;24,8;56,72;9,45;36,60;30,20"
theorem row151_84 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 151 23 [86, 87] := by
  apply Row.certified row151_84C ha
  decide +kernel
private def row151_86C : Row.Cert := cliques% "87,64;86,65;85,66;33,88;82,69;81,70;76,75;74,77;71,80;67,84;61,90;39,78;27,54;16,48;7,42;21,28;4,12;14,35;63,18;2,6;3,15;10,40;24,8;56,72;9,45;36,60;30,20"
theorem row151_86 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 151 25 [88, 90] := by
  apply Row.certified row151_86C ha
  decide +kernel
private def row157_80C : Row.Cert := cliques% "82,75;81,76;55,66;44,77;39,78;27,54;16,48;80,20;5,45;7,42;21,28;70,30;4,12;14,35;63,18;9,72;56,8;24,40;10,15;60,36;3,6"
theorem row157_80 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 157 20 [82] := by
  apply Row.certified row157_80C ha
  decide +kernel
private def row157_82C : Row.Cert := cliques% "85,72;82,75;81,76;55,66;44,77;39,78;27,54;16,48;80,20;5,45;9,18;7,42;56,8;21,28;70,30;4,12;36,60;24,40;10,15;3,6;35,14;84,63"
theorem row157_82 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 157 21 [85] := by
  apply Row.certified row157_82C ha
  decide +kernel
private def row157_84C : Row.Cert := cliques% "87,70;86,71;85,72;82,75;81,76;55,66;44,77;39,78;27,54;16,48;80,20;5,45;9,18;7,42;56,8;21,28;4,12;36,60;24,40;2,6;3,15;30,10;35,14;84,63"
theorem row157_84 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 157 22 [86, 87] := by
  apply Row.certified row157_84C ha
  decide +kernel
private def row157_86C : Row.Cert := cliques% "87,70;86,71;85,72;82,75;81,76;69,88;33,66;67,90;44,77;39,78;27,54;16,48;80,20;5,45;9,18;7,42;56,8;21,28;4,12;36,60;24,40;2,6;3,15;30,10;35,14;84,63"
theorem row157_86 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 157 24 [88, 90] := by
  apply Row.certified row157_86C ha
  decide +kernel
private def row157_88C : Row.Cert := cliques% "92,65;87,70;86,71;85,72;82,75;81,76;69,88;33,66;67,90;44,77;39,78;91,7;27,54;16,48;80,20;5,45;9,18;2,6;3,15;35,63;14,42,84;56,8;21,28;4,12;36,60;30,10;40,24"
theorem row157_88 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 157 26 [91, 92] := by
  apply Row.certified row157_88C ha
  decide +kernel
private def row163_80C : Row.Cert := cliques% "82,81;55,66;50,75;44,77;39,78;27,54;16,48;80,20;5,45;7,42;21,28;70,30;4,12;14,35;63,18;9,72;56,8;24,40;10,15;60,36;3,6"
theorem row163_80 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 163 20 [82] := by
  apply Row.certified row163_80C ha
  decide +kernel
private def row163_82C : Row.Cert := cliques% "85,78;82,81;55,66;50,75;44,77;27,54;16,48;80,20;5,45;7,42;21,28;70,30;4,12;2,6;3,15;10,40;60,36;18,9;72,24;8,56;63,35;14,84"
theorem row163_82 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 163 21 [85] := by
  apply Row.certified row163_82C ha
  decide +kernel
private def row163_84C : Row.Cert := cliques% "87,76;86,77;85,78;82,81;55,66;50,75;27,54;16,48;80,20;5,45;7,42;21,28;70,30;4,12;2,6;3,15;10,40;60,36;18,9;72,24;8,56;63,35;14,84"
theorem row163_84 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 163 22 [87] := by
  apply Row.certified row163_84C ha
  decide +kernel
private def row163_86C : Row.Cert := cliques% "87,76;86,77;85,78;82,81;55,66;33,88;50,75;27,54;16,48;80,20;5,45;7,42;21,28;70,30;4,12;2,6;3,15;35,14;84,63;10,40;60,36;18,9;90,72;56,8"
theorem row163_86 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 163 23 [90] := by
  apply Row.certified row163_86C ha
  decide +kernel
private def row163_88C : Row.Cert := cliques% "92,71;87,76;86,77;85,78;82,81;55,66;33,88;50,75;27,54;16,48;80,20;5,45;2,6;3,15;35,14;63,18;9,72;91,7;56,8;24,40;10,90,30;70,28;21,42;4,12;84,60"
theorem row163_88 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 163 24 [91, 92] := by
  apply Row.certified row163_88C ha
  decide +kernel
private def row163_90C : Row.Cert := cliques% "94,69;93,70;92,71;87,76;86,77;85,78;82,81;55,66;33,88;50,75;27,54;16,48;80,20;5,45;2,6;3,15;35,14;63,18;9,72;91,7;56,8;24,40;10,90,30;42,21;28,4;84,12,60"
theorem row163_90 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 163 26 [93, 94] := by
  apply Row.certified row163_90C ha
  decide +kernel
private def row167_82C : Row.Cert := cliques% "85,82;55,66;50,75;44,77;39,78;27,54;16,48;80,20;5,45;7,42;21,28;70,30;4,12;2,6;3,15;10,40;60,36;18,9;72,24;8,56;63,35;14,84"
theorem row167_82 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 167 21 [85] := by
  apply Row.certified row167_82C ha
  decide +kernel
private def row167_84C : Row.Cert := cliques% "87,80;86,81;85,82;55,66;50,75;44,77;39,78;27,54;16,48;7,42;21,28;70,30;4,12;2,6;3,15;10,40;24,8;56,72;9,18;63,35;14,84;60,20;5,45"
theorem row167_84 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 167 22 [87] := by
  apply Row.certified row167_84C ha
  decide +kernel
private def row167_86C : Row.Cert := cliques% "87,80;86,81;85,82;55,66;33,88;50,75;44,77;39,78;27,54;16,48;7,42;21,28;70,30;4,12;2,6;3,15;35,14;84,63;10,40;24,8;56,72;9,18;90,45;36,60;20,5"
theorem row167_86 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 167 23 [88, 90] := by
  apply Row.certified row167_86C ha
  decide +kernel
private def row167_88C : Row.Cert := cliques% "92,75;87,80;86,81;85,82;76,91;7,42;55,66;33,88;44,77;21,28;70,30;4,12;39,78;27,54;16,48;2,6;3,15;35,14;84,63;10,40;24,8;56,72;9,18;90,45;36,60;20,5"
theorem row167_88 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 167 25 [92] := by
  apply Row.certified row167_88C ha
  decide +kernel
private def row167_90C : Row.Cert := cliques% "93,74;92,75;87,80;86,81;85,82;76,91;7,42;55,66;33,88;44,77;21,28;70,30;4,12;39,78;27,54;16,48;2,6;3,15;35,14;84,63;10,40;24,8;56,72;9,18;90,45;36,60;20,5"
theorem row167_90 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 167 26 [94] := by
  apply Row.certified row167_90C ha
  decide +kernel
private def row173_84C : Row.Cert := cliques% "87,86;55,66;50,75;44,77;39,78;27,54;16,48;80,20;5,45;7,42;21,28;70,30;4,12;2,6;3,15;10,40;60,36;18,9;72,24;8,56;63,35;14,84"
theorem row173_84 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 173 21 [87] := by
  apply Row.certified row173_84C ha
  decide +kernel
private def row173_88C : Row.Cert := cliques% "92,81;87,86;85,88;33,66;82,91;7,42;50,75;44,77;21,28;70,30;4,12;39,78;27,54;16,48;80,20;5,45;2,6;3,15;35,14;84,63;10,40;60,36;18,9;90,72;56,8"
theorem row173_88 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 173 24 [92] := by
  apply Row.certified row173_88C ha
  decide +kernel
private def row173_90C : Row.Cert := cliques% "93,80;92,81;87,86;85,88;33,66;82,91;7,42;50,75;44,77;21,28;70,30;4,12;39,78;27,54;16,48;2,6;3,15;35,14;84,63;10,40;24,8;56,72;9,18;90,45;36,60;20,5"
theorem row173_90 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 173 25 [94] := by
  apply Row.certified row173_90C ha
  decide +kernel
private def row173_92C : Row.Cert := cliques% "95,78;93,80;92,81;87,86;85,88;33,66;82,91;7,42;50,75;44,77;21,28;70,30;4,12;32,96;27,54;16,48;2,6;3,15;35,14;84,63;10,40;24,8;56,72;9,18;90,45;36,60;20,5"
theorem row173_92 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 173 26 [96] := by
  apply Row.certified row173_92C ha
  decide +kernel
private def row179_90C : Row.Cert := cliques% "94,85;93,86;92,87;55,66;33,88;50,75;44,77;39,78;91,7;27,54;16,48;80,20;5,45;2,6;3,15;35,14;63,18;9,72;56,8;24,40;10,90,30;70,28;21,42;4,12;84,60"
theorem row179_90 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 179 24 [93, 94] := by
  apply Row.certified row179_90C ha
  decide +kernel
private def row179_92C : Row.Cert := cliques% "95,84;94,85;93,86;92,87;55,66;33,88;50,75;44,77;39,78;91,7;32,96;27,54;16,48;80,20;5,45;2,6;3,15;35,14;63,18;9,72;56,8;24,40;10,90,30;70,28;21,42;4,12;60,36"
theorem row179_92 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 179 26 [95, 96] := by
  apply Row.certified row179_92C ha
  decide +kernel
private def row181_92C : Row.Cert := cliques% "95,86;94,87;93,88;33,66;85,96;50,75;44,77;39,78;27,54;16,48;80,20;5,45;2,6;3,15;35,14;63,18;9,72;56,8;24,40;10,90,30;70,28;21,42;7,91;4,12;84,60"
theorem row181_92 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 181 24 [95, 96] := by
  apply Row.certified row181_92C ha
  decide +kernel
private def row181_94C : Row.Cert := cliques% "95,86;94,87;93,88;33,66;22,99;85,96;50,75;44,77;39,78;27,54;16,48;80,20;5,45;2,6;3,15;35,14;63,18;9,72;56,8;24,40;10,90,30;70,28;21,42;7,91;4,12;84,60"
theorem row181_94 (A : Nat → Bool) (N : Nat) (ha : Free A) : ValidRow A P N 181 26 [99] := by
  apply Row.certified row181_94C ha
  decide +kernel
theorem done : Target.Need0 :=
  nextLevel (consClaim (extract Strong327.LargerRows_1_6 0 6 (by decide +kernel)) (nilClaim)) (
  nextLevel (consClaim (extract Strong327.LargerRows_1_12 0 12 (by decide +kernel)) (nilClaim)) (
  nextLevel (consClaim (extract Strong327.LargerRows_1_15 0 15 (by decide +kernel)) (nilClaim)) (
  nextLevel (consClaim (extract Strong327.LargerRows_1_18 0 18 (by decide +kernel)) (nilClaim)) (
  nextLevel (consClaim (extract Strong327.LargerRows_1_20 0 20 (by decide +kernel)) (nilClaim)) (
  nextLevel (consClaim (extract Strong327.LargerRows_1_24 0 24 (by decide +kernel)) (nilClaim)) (
  nextLevel (consClaim (extract Strong327.LargerRows_1_28 0 28 (by decide +kernel)) (nilClaim)) (
  nextLevel (consClaim (extract Strong327.LargerRows_1_30 0 30 (by decide +kernel)) (nilClaim)) (
  nextLevel (consClaim (extract Strong327.LargerRows_1_35 0 35 (by decide +kernel)) (nilClaim)) (
  nextLevel (consClaim (extract Strong327.LargerRows_73_37 9 37 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_79_40 9 40 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_1_42 0 42 (by decide +kernel)) (nilClaim)))) (
  nextLevel (consClaim (extract Strong327.LargerRows_73_39 0 39 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_79_41 0 41 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_83_43 10 43 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_1_45 0 45 (by decide +kernel)) (nilClaim))))) (
  nextLevel (consClaim (extract Strong327.LargerRows_73_40 0 40 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_79_42 0 42 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_83_44 0 44 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_89_46 11 46 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_1_48 0 48 (by decide +kernel)) (nilClaim)))))) (
  nextLevel (consClaim (extract Strong327.LargerRows_73_41 0 41 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_79_43 0 43 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_83_45 0 45 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_89_48 0 48 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_97_50 12 50 (by decide +kernel)) (consClaim (extract row101_51 0 51 (by decide +kernel)) (consClaim (extract row103_52 0 52 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_1_54 0 54 (by decide +kernel)) (nilClaim))))))))) (
  nextLevel (consClaim (extract Strong327.LargerRows_73_42 0 42 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_79_45 0 45 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_83_46 0 46 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_89_49 0 49 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_97_51 0 51 (by decide +kernel)) (consClaim (extract row101_52 0 52 (by decide +kernel)) (consClaim (extract row103_53 0 53 (by decide +kernel)) (consClaim (extract row107_55 0 55 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_1_56 0 56 (by decide +kernel)) (nilClaim)))))))))) (
  nextLevel (consClaim (extract Strong327.LargerRows_73_44 0 44 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_79_46 0 46 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_83_47 0 47 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_89_50 0 50 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_97_53 0 53 (by decide +kernel)) (consClaim (extract row101_54 0 54 (by decide +kernel)) (consClaim (extract row103_54 0 54 (by decide +kernel)) (consClaim (extract row107_56 0 56 (by decide +kernel)) (consClaim (extract row109_57 0 57 (by decide +kernel)) (consClaim (extract row113_58 0 58 (by decide +kernel)) (consClaim (extract Strong327.FractionRows_1_60 0 60 (by decide +kernel)) (nilClaim)))))))))))) (
  nextLevel (consClaim (extract Strong327.LargerRows_73_46 0 46 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_79_47 0 47 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_83_48 0 48 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_89_51 0 51 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_97_54 0 54 (by decide +kernel)) (consClaim (extract row101_55 0 55 (by decide +kernel)) (consClaim (extract row103_56 0 56 (by decide +kernel)) (consClaim (extract row107_57 0 57 (by decide +kernel)) (consClaim (extract row109_58 0 58 (by decide +kernel)) (consClaim (extract row113_60 0 60 (by decide +kernel)) (consClaim (extract row127_65 0 65 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_1_66 0 66 (by decide +kernel)) (nilClaim))))))))))))) (
  nextLevel (consClaim (extract Strong327.LargerRows_73_47 0 47 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_79_48 0 48 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_83_49 0 49 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_89_52 0 52 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_97_56 0 56 (by decide +kernel)) (consClaim (extract row101_56 0 56 (by decide +kernel)) (consClaim (extract row103_57 0 57 (by decide +kernel)) (consClaim (extract row107_58 0 58 (by decide +kernel)) (consClaim (extract row109_59 0 59 (by decide +kernel)) (consClaim (extract row113_61 0 61 (by decide +kernel)) (consClaim (extract row127_66 0 66 (by decide +kernel)) (consClaim (extract row131_67 0 67 (by decide +kernel)) (consClaim (extract row137_69 0 69 (by decide +kernel)) (consClaim (extract row139_70 0 70 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_1_72 0 72 (by decide +kernel)) (nilClaim)))))))))))))))) (
  nextLevel (consClaim (extract Strong327.LargerRows_73_48 0 48 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_79_50 0 50 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_83_50 0 50 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_89_53 0 53 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_97_57 0 57 (by decide +kernel)) (consClaim (extract row101_57 0 57 (by decide +kernel)) (consClaim (extract row103_59 0 59 (by decide +kernel)) (consClaim (extract row107_60 0 60 (by decide +kernel)) (consClaim (extract row109_60 0 60 (by decide +kernel)) (consClaim (extract row113_62 0 62 (by decide +kernel)) (consClaim (extract row127_67 0 67 (by decide +kernel)) (consClaim (extract row131_69 0 69 (by decide +kernel)) (consClaim (extract row137_70 0 70 (by decide +kernel)) (consClaim (extract row139_71 0 71 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_1_74 0 75 (by decide +kernel)) (nilClaim)))))))))))))))) (
  nextLevel (consClaim (extract Strong327.LargerRows_73_50 0 50 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_83_51 0 51 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_79_52 0 52 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_89_54 0 54 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_97_58 0 58 (by decide +kernel)) (consClaim (extract row101_58 0 58 (by decide +kernel)) (consClaim (extract row103_60 0 60 (by decide +kernel)) (consClaim (extract row107_61 0 61 (by decide +kernel)) (consClaim (extract row109_62 0 62 (by decide +kernel)) (consClaim (extract row113_63 0 63 (by decide +kernel)) (consClaim (extract row127_68 0 68 (by decide +kernel)) (consClaim (extract row131_70 0 70 (by decide +kernel)) (consClaim (extract row137_72 0 72 (by decide +kernel)) (consClaim (extract row139_72 0 72 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_1_76 0 77 (by decide +kernel)) (nilClaim)))))))))))))))) (
  nextLevel (consClaim (extract Strong327.LargerRows_73_51 0 51 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_83_52 0 52 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_79_53 0 53 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_89_55 0 55 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_97_59 0 59 (by decide +kernel)) (consClaim (extract row101_60 0 60 (by decide +kernel)) (consClaim (extract row103_62 0 62 (by decide +kernel)) (consClaim (extract row107_63 0 63 (by decide +kernel)) (consClaim (extract row109_63 0 63 (by decide +kernel)) (consClaim (extract row113_64 0 64 (by decide +kernel)) (consClaim (extract row127_69 0 69 (by decide +kernel)) (consClaim (extract row131_71 0 71 (by decide +kernel)) (consClaim (extract row139_74 0 74 (by decide +kernel)) (consClaim (extract row137_74 0 75 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_1_77 0 78 (by decide +kernel)) (nilClaim)))))))))))))))) (
  nextLevel (consClaim (extract Strong327.LargerRows_73_52 0 52 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_79_54 0 54 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_83_54 0 54 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_89_56 0 56 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_97_60 0 60 (by decide +kernel)) (consClaim (extract row101_62 0 62 (by decide +kernel)) (consClaim (extract row103_63 0 63 (by decide +kernel)) (consClaim (extract row107_64 0 64 (by decide +kernel)) (consClaim (extract row109_65 0 65 (by decide +kernel)) (consClaim (extract row113_66 0 66 (by decide +kernel)) (consClaim (extract row127_70 0 70 (by decide +kernel)) (consClaim (extract row131_72 0 72 (by decide +kernel)) (consClaim (extract row139_74 1 75 (by decide +kernel)) (consClaim (extract row137_76 0 76 (by decide +kernel)) (consClaim (extract row149_78 0 80 (by decide +kernel)) (consClaim (extract row151_78 0 80 (by decide +kernel)) (consClaim (extract row157_80 0 82 (by decide +kernel)) (consClaim (extract row163_80 0 82 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_1_81 0 84 (by decide +kernel)) (nilClaim)))))))))))))))))))) (
  nextLevel (consClaim (extract Strong327.LargerRows_73_54 0 54 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_79_56 0 56 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_83_56 0 56 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_89_57 0 57 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_97_61 0 61 (by decide +kernel)) (consClaim (extract row101_63 0 63 (by decide +kernel)) (consClaim (extract row103_64 0 64 (by decide +kernel)) (consClaim (extract row107_66 0 66 (by decide +kernel)) (consClaim (extract row109_66 0 66 (by decide +kernel)) (consClaim (extract row113_67 0 67 (by decide +kernel)) (consClaim (extract row127_72 0 72 (by decide +kernel)) (consClaim (extract row131_74 0 74 (by decide +kernel)) (consClaim (extract row137_76 1 77 (by decide +kernel)) (consClaim (extract row139_76 0 77 (by decide +kernel)) (consClaim (extract row149_80 0 81 (by decide +kernel)) (consClaim (extract row151_80 0 82 (by decide +kernel)) (consClaim (extract row157_82 0 85 (by decide +kernel)) (consClaim (extract row163_82 0 85 (by decide +kernel)) (consClaim (extract row167_82 0 85 (by decide +kernel)) (consClaim (extract row173_84 0 87 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_1_85 0 88 (by decide +kernel)) (nilClaim)))))))))))))))))))))) (
  nextLevel (consClaim (extract Strong327.LargerRows_73_56 0 56 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_79_57 0 57 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_83_57 0 57 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_89_58 0 58 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_97_63 0 63 (by decide +kernel)) (consClaim (extract row101_64 0 64 (by decide +kernel)) (consClaim (extract row103_65 0 65 (by decide +kernel)) (consClaim (extract row107_67 0 67 (by decide +kernel)) (consClaim (extract row109_68 0 68 (by decide +kernel)) (consClaim (extract row113_69 0 69 (by decide +kernel)) (consClaim (extract row127_74 0 74 (by decide +kernel)) (consClaim (extract row131_74 1 75 (by decide +kernel)) (consClaim (extract row137_78 0 78 (by decide +kernel)) (consClaim (extract row139_78 0 78 (by decide +kernel)) (consClaim (extract row149_80 1 82 (by decide +kernel)) (consClaim (extract row151_82 0 85 (by decide +kernel)) (consClaim (extract row157_84 0 86 (by decide +kernel)) (consClaim (extract row163_84 0 87 (by decide +kernel)) (consClaim (extract row167_84 0 87 (by decide +kernel)) (consClaim (extract Strong327.FractionRows_1_86 1 90 (by decide +kernel)) (nilClaim))))))))))))))))))))) (
  nextLevel (consClaim (extract Strong327.LargerRows_73_57 0 57 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_79_58 0 58 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_83_58 0 58 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_89_60 0 60 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_97_64 0 64 (by decide +kernel)) (consClaim (extract row101_65 0 65 (by decide +kernel)) (consClaim (extract row103_66 0 66 (by decide +kernel)) (consClaim (extract row107_68 0 68 (by decide +kernel)) (consClaim (extract row109_69 0 69 (by decide +kernel)) (consClaim (extract row113_70 0 70 (by decide +kernel)) (consClaim (extract row127_74 1 75 (by decide +kernel)) (consClaim (extract row131_76 0 76 (by decide +kernel)) (consClaim (extract row137_78 1 80 (by decide +kernel)) (consClaim (extract row139_78 1 80 (by decide +kernel)) (consClaim (extract row149_82 0 84 (by decide +kernel)) (consClaim (extract row151_84 0 86 (by decide +kernel)) (consClaim (extract row157_84 1 87 (by decide +kernel)) (consClaim (extract row167_86 0 88 (by decide +kernel)) (consClaim (extract row163_86 0 90 (by decide +kernel)) (consClaim (extract Strong327.FractionRows_1_87 0 91 (by decide +kernel)) (nilClaim))))))))))))))))))))) (
  nextLevel (consClaim (extract Strong327.LargerRows_73_59 0 59 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_79_60 0 60 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_83_60 0 60 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_89_63 0 63 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_97_65 0 65 (by decide +kernel)) (consClaim (extract row101_66 0 66 (by decide +kernel)) (consClaim (extract row103_67 0 67 (by decide +kernel)) (consClaim (extract row107_69 0 69 (by decide +kernel)) (consClaim (extract row109_70 0 70 (by decide +kernel)) (consClaim (extract row113_72 0 72 (by decide +kernel)) (consClaim (extract row127_76 0 76 (by decide +kernel)) (consClaim (extract row131_76 1 77 (by decide +kernel)) (consClaim (extract row137_80 0 81 (by decide +kernel)) (consClaim (extract row139_80 0 81 (by decide +kernel)) (consClaim (extract row149_82 1 85 (by decide +kernel)) (consClaim (extract row151_84 1 87 (by decide +kernel)) (consClaim (extract row157_86 0 88 (by decide +kernel)) (consClaim (extract row167_86 1 90 (by decide +kernel)) (consClaim (extract row163_88 0 91 (by decide +kernel)) (consClaim (extract row173_88 0 92 (by decide +kernel)) (consClaim (extract row179_90 0 93 (by decide +kernel)) (consClaim (extract row181_92 0 95 (by decide +kernel)) (consClaim (extract Strong327.FractionRows_1_92 0 96 (by decide +kernel)) (nilClaim)))))))))))))))))))))))) (
  nextLevel (consClaim (extract Strong327.LargerRows_73_60 0 60 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_83_61 0 61 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_79_62 0 62 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_89_64 0 64 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_97_66 0 66 (by decide +kernel)) (consClaim (extract row101_67 0 67 (by decide +kernel)) (consClaim (extract row103_69 0 69 (by decide +kernel)) (consClaim (extract row107_70 0 70 (by decide +kernel)) (consClaim (extract row109_71 0 71 (by decide +kernel)) (consClaim (extract row113_74 0 74 (by decide +kernel)) (consClaim (extract row127_76 1 77 (by decide +kernel)) (consClaim (extract row131_78 0 78 (by decide +kernel)) (consClaim (extract row137_80 1 82 (by decide +kernel)) (consClaim (extract row139_80 1 82 (by decide +kernel)) (consClaim (extract row149_84 0 87 (by decide +kernel)) (consClaim (extract row151_86 0 88 (by decide +kernel)) (consClaim (extract row157_86 1 90 (by decide +kernel)) (consClaim (extract row163_88 1 92 (by decide +kernel)) (consClaim (extract row167_88 0 92 (by decide +kernel)) (consClaim (extract row173_90 0 94 (by decide +kernel)) (consClaim (extract row179_90 1 94 (by decide +kernel)) (consClaim (extract row181_92 1 96 (by decide +kernel)) (consClaim (extract Strong327.FractionRows_1_94 0 99 (by decide +kernel)) (nilClaim)))))))))))))))))))))))) (
  nextLevel (consClaim (extract Strong327.LargerRows_73_61 0 61 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_83_62 0 62 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_79_63 0 63 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_89_66 0 66 (by decide +kernel)) (consClaim (extract Strong327.LargerRows_97_68 0 68 (by decide +kernel)) (consClaim (extract row101_68 0 68 (by decide +kernel)) (consClaim (extract row103_70 0 70 (by decide +kernel)) (consClaim (extract row107_71 0 71 (by decide +kernel)) (consClaim (extract row109_72 0 72 (by decide +kernel)) (consClaim (extract row113_74 1 75 (by decide +kernel)) (consClaim (extract row127_78 0 78 (by decide +kernel)) (consClaim (extract row131_78 1 80 (by decide +kernel)) (consClaim (extract row137_82 0 84 (by decide +kernel)) (consClaim (extract row139_82 0 85 (by decide +kernel)) (consClaim (extract row149_86 0 88 (by decide +kernel)) (consClaim (extract row151_86 1 90 (by decide +kernel)) (consClaim (extract row157_88 0 91 (by decide +kernel)) (consClaim (extract row163_90 0 93 (by decide +kernel)) (consClaim (extract row167_90 0 94 (by decide +kernel)) (consClaim (extract row179_92 0 95 (by decide +kernel)) (consClaim (extract row173_92 0 96 (by decide +kernel)) (consClaim (extract row181_94 0 99 (by decide +kernel)) (consClaim (extract Strong327.FractionRows_1_95 0 100 (by decide +kernel)) (nilClaim)))))))))))))))))))))))) (
  stopLevel)))))))))))))))))))))))))))
end Strong327.Block0
