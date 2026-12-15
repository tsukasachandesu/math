# Alpöge 氏らの Lean 形式証明

11月と12月に公開された Lean ソースを、このディレクトリに収録しています。下のリンクから、各プロジェクトのファイルを直接開けます。

| 公開版 | コード | Lean | Mathlib |
| --- | --- | --- | --- |
| 2026年11月20日 | [リーマン予想とディリクレ L 関数に対する一般化リーマン予想](rh-grh/lean/) | 4.33.1 | `0df444a3` |
| 2026年12月14日 | [abc 予想・拡張リーマン予想などの41命題（15プロジェクト）](arithmetic/Arithmetic/) | 4.34.1 | `d13f23b7` |

## 手元でコードを開く

通常の `git clone` で両方のソースを取得できます。11月分は `alpoge/rh-grh/lean/`、12月分は `alpoge/arithmetic/Arithmetic/project-*/` がそれぞれ独立した Lake プロジェクトです。各ディレクトリで指定された Lean と Mathlib のバージョンを使用します。親リポジトリの `lean/` のビルドには含まれません。

## 11月のリーマン予想と一般化リーマン予想

Levent Alpöge 氏が Claude とともに作成し、[11月20日の発表](https://alpo.ge/remark.pdf)に添えた原版です。[命題の定義](rh-grh/lean/src/Statements.lean)と[主要な5定理](rh-grh/lean/src/Main.lean)から読めます。リーマン予想は `riemannHypothesis`、ディリクレ L 関数の臨界帯にある零点については `LFunction_eq_zero_re` を参照してください。

[Andrew Sutherland 氏による検証記録（MIT）](https://math.mit.edu/~drew/grh/) · [非公式ミラーの出典とハッシュ値](https://github.com/jsmorph/rh/tree/ecd09ff9b4aaf6c08f2b5ef17dc49ca9648a77de)

## 12月の41命題と証明ファイル

Alpöge 氏と匿名の共同研究者が Claude を用いて作成した形式証明です。[12月7日公開の命題](https://alpo.ge/statements_only.tar.gz)に対応する証明を、[MIT の検証記録](https://math.mit.edu/~drew/alpoge-anon-claude/)の順に並べました。[配布元のソースとハッシュ値](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html)も参照できます。

リンクは各プロジェクトの `src/Statements/` にある証明ファイルを開きます。例えば、2番の有理数上の abc 予想は `project-11`、20番の拡張リーマン予想は `project-zeros` にあります。複数のファイルに分かれる場合は、プロジェクト名の末尾とファイル名の `Proved` に続く記号を示します。

| 番号 | 命題名 | 証明ファイル（プロジェクト · 記号） |
| ---: | --- | --- |
| 1 | `AbcInequalityFields` | [13](arithmetic/Arithmetic/project-13/src/Statements/AbcInequalityFieldsProved.lean) |
| 2 | `AbcInequalityRationals` | [11](arithmetic/Arithmetic/project-11/src/Statements/AbcInequalityRationalsProved.lean) |
| 3 | `AbcInequalityRelative` | [02 · B](arithmetic/Arithmetic/project-02/src/Statements/AbcInequalityRelativeProvedB.lean) / [13 · A](arithmetic/Arithmetic/project-13/src/Statements/AbcInequalityRelativeProvedA.lean) |
| 4 | `ArtinHolomorphy` | [zeros](arithmetic/Arithmetic/project-zeros/src/Statements/ArtinHolomorphyProved.lean) |
| 5 | `BogomolovMiyaokaYau` | [02](arithmetic/Arithmetic/project-02/src/Statements/BogomolovMiyaokaYauProved.lean) |
| 6 | `BombieriLangConjecture` | [01 · B](arithmetic/Arithmetic/project-01/src/Statements/BombieriLangConjectureProvedB.lean) / [05 · A](arithmetic/Arithmetic/project-05/src/Statements/BombieriLangConjectureProvedA.lean) |
| 7 | `BombieriLangHeights` | [04 · A](arithmetic/Arithmetic/project-04/src/Statements/BombieriLangHeightsProvedA.lean) / [05 · C](arithmetic/Arithmetic/project-05/src/Statements/BombieriLangHeightsProvedC.lean) / [09 · D](arithmetic/Arithmetic/project-09/src/Statements/BombieriLangHeightsProvedD.lean) |
| 8 | `BombieriLangHypersurface` | [04](arithmetic/Arithmetic/project-04/src/Statements/BombieriLangHypersurfaceProved.lean) |
| 9 | `ClassGroupsAndFields` | [11](arithmetic/Arithmetic/project-11/src/Statements/ClassGroupsAndFieldsProved.lean) |
| 10 | `DedekindConjecture` | [zeros · C](arithmetic/Arithmetic/project-zeros/src/Statements/DedekindConjectureProvedC.lean) / [zeros · E](arithmetic/Arithmetic/project-zeros/src/Statements/DedekindConjectureProvedE.lean) |
| 11 | `EffectiveFaltings` | [02](arithmetic/Arithmetic/project-02/src/Statements/EffectiveFaltingsProved.lean) |
| 12 | `EffectiveFaltingsCosets` | [05](arithmetic/Arithmetic/project-05/src/Statements/EffectiveFaltingsCosetsProved.lean) |
| 13 | `EffectiveMordell` | [03](arithmetic/Arithmetic/project-03/src/Statements/EffectiveMordellProved.lean) |
| 14 | `EffectiveMordellSharp` | [03 · A](arithmetic/Arithmetic/project-03/src/Statements/EffectiveMordellSharpProvedA.lean) / [06 · B](arithmetic/Arithmetic/project-06/src/Statements/EffectiveMordellSharpProvedB.lean) |
| 15 | `EffectiveRidout` | [03](arithmetic/Arithmetic/project-03/src/Statements/EffectiveRidoutProved.lean) |
| 16 | `EffectiveRoth` | [11](arithmetic/Arithmetic/project-11/src/Statements/EffectiveRothProved.lean) |
| 17 | `EffectiveShafarevich` | [02](arithmetic/Arithmetic/project-02/src/Statements/EffectiveShafarevichProved.lean) |
| 18 | `EffectiveSubspace` | [11](arithmetic/Arithmetic/project-11/src/Statements/EffectiveSubspaceProved.lean) |
| 19 | `ErdosSzemeredi` | [03](arithmetic/Arithmetic/project-03/src/Statements/ErdosSzemerediProved.lean) |
| 20 | `ExtendedRiemannHypothesis` | [zeros · B](arithmetic/Arithmetic/project-zeros/src/Statements/ExtendedRiemannHypothesisProvedB.lean) |
| 21 | `FourTermEquation` | [12 · A](arithmetic/Arithmetic/project-12/src/Statements/FourTermEquationProvedA.lean) |
| 22 | `FueterPolyaConjecture` | [05 · B](arithmetic/Arithmetic/project-05/src/Statements/FueterPolyaConjectureProvedB.lean) / [07 · A](arithmetic/Arithmetic/project-07/src/Statements/FueterPolyaConjectureProvedA.lean) |
| 23 | `FueterPolyaExplicit` | [03](arithmetic/Arithmetic/project-03/src/Statements/FueterPolyaExplicitProved.lean) |
| 24 | `HeightConjecture` | [03](arithmetic/Arithmetic/project-03/src/Statements/HeightConjectureProved.lean) |
| 25 | `LangSilvermanConjecture` | [01](arithmetic/Arithmetic/project-01/src/Statements/LangSilvermanConjectureProved.lean) |
| 26 | `MordellPlaneCurves` | [11](arithmetic/Arithmetic/project-11/src/Statements/MordellPlaneCurvesProved.lean) |
| 27 | `PolynomialValues` | [07 · A](arithmetic/Arithmetic/project-07/src/Statements/PolynomialValuesProvedA.lean) / [07 · B](arithmetic/Arithmetic/project-07/src/Statements/PolynomialValuesProvedB.lean) |
| 28 | `SerreUniformityQuestion` | [04 · WB](arithmetic/Arithmetic/project-04/src/Statements/SerreUniformityQuestionProvedWB.lean) / [06 · WA](arithmetic/Arithmetic/project-06/src/Statements/SerreUniformityQuestionProvedWA.lean) / [07 · WD](arithmetic/Arithmetic/project-07/src/Statements/SerreUniformityQuestionProvedWD.lean) / [08 · WC](arithmetic/Arithmetic/project-08/src/Statements/SerreUniformityQuestionProvedWC.lean) |
| 29 | `ShafarevichVarieties` | [01 · A](arithmetic/Arithmetic/project-01/src/Statements/ShafarevichVarietiesProvedA.lean) / [01 · B](arithmetic/Arithmetic/project-01/src/Statements/ShafarevichVarietiesProvedB.lean) |
| 30 | `SharpMordellConjecture` | [02](arithmetic/Arithmetic/project-02/src/Statements/SharpMordellConjectureProved.lean) |
| 31 | `SkolemPositivity` | [03](arithmetic/Arithmetic/project-03/src/Statements/SkolemPositivityProved.lean) |
| 32 | `SkolemProblem` | [03](arithmetic/Arithmetic/project-03/src/Statements/SkolemProblemProved.lean) |
| 33 | `SzpiroConjecture` | [05 · A](arithmetic/Arithmetic/project-05/src/Statements/SzpiroConjectureProvedA.lean) / [10 · B](arithmetic/Arithmetic/project-10/src/Statements/SzpiroConjectureProvedB.lean) |
| 34 | `SzpiroConjectureSharp` | [01 · F](arithmetic/Arithmetic/project-01/src/Statements/SzpiroConjectureSharpProvedF.lean) / [10 · Q](arithmetic/Arithmetic/project-10/src/Statements/SzpiroConjectureSharpProvedQ.lean) |
| 35 | `TorsionConjecture` | [01](arithmetic/Arithmetic/project-01/src/Statements/TorsionConjectureProved.lean) |
| 36 | `UniformBombieriLang` | [04](arithmetic/Arithmetic/project-04/src/Statements/UniformBombieriLangProved.lean) |
| 37 | `UniformMordellCount` | [08](arithmetic/Arithmetic/project-08/src/Statements/UniformMordellCountProved.lean) |
| 38 | `UniformMordellCountSharp` | [03 · C](arithmetic/Arithmetic/project-03/src/Statements/UniformMordellCountSharpProvedC.lean) / [08 · M](arithmetic/Arithmetic/project-08/src/Statements/UniformMordellCountSharpProvedM.lean) |
| 39 | `VojtaConjecture` | [06](arithmetic/Arithmetic/project-06/src/Statements/VojtaConjectureProved.lean) |
| 40 | `ZilberPinkConjecture` | [zilber-pink · C](arithmetic/Arithmetic/project-zilber-pink/src/Statements/ZilberPinkConjectureProvedC.lean) |
| 41 | `ZilberPinkHeights` | [zilber-pink · C](arithmetic/Arithmetic/project-zilber-pink/src/Statements/ZilberPinkHeightsProvedC.lean) |

## 出典と利用条件

11月分は [jsmorph/rh](https://github.com/jsmorph/rh/tree/ecd09ff9b4aaf6c08f2b5ef17dc49ca9648a77de/lean) の `lean/`、12月分は [Deicyde/alpoge-dec14](https://github.com/Deicyde/alpoge-dec14/tree/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic) の `Arithmetic/` をそのまま収録しています。いずれも非公式ミラーです。各ミラーによると原配布物にライセンスの明記はありません。これらのソースに本リポジトリ独自のライセンスを付与するものではありません。検証結果は上記の MIT の記録に基づきます。
