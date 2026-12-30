import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Coordinates
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.CoxRing
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Koszul.Main
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Stars.Exactness.Defs
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Stars.Factors.Basic
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.BranchesRoots
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.IntegralHomotopy
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Relations.LineDifferences

noncomputable section

namespace SteinbergRankThree.Picard

open GaussianFoundations Maass RankTwoForms Half Lam Filter Finset MulOpposite

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {R : Roots K ι} (A : (κ → ℕ) → R.At) (w : Width) (μ : admissible ι) (l : κ → admissible ι) (D : κ → ℕ) {n : κ → ℕ} (x : ∀ j, Fin (n j) → Scalars σ ι)
  (U S : Set Site)

theorem Roots.At.Maps.image_D_le {A B : R.At} {f} (h : A.Maps B f) {L : Frame K 𝔾 Lam.Point} (d : Disjoint (⋃ a, R.sites a) L.sites) (i ψ) :
    (A.op B f).val.image (L.D (A.frame i) ψ) ≤ L.D (B.frame i) ψ := by
  have idle {X : K.Sub Unit} (o : On L.sites X) : (A.op B f).val.image X ≤ X := Modules.image_le_of_off (on_op h.1) o d
  have inf {X Y X' Y'} (a : (A.op B f).val.image X ≤ X') (b : (A.op B f).val.image Y ≤ Y') : (A.op B f).val.image (X ⊓ Y) ≤ X' ⊓ Y' :=
    le_inf (by grw [inf_le_left, a]) (by grw [inf_le_right, b])
  refine inf (inf (idle L.on_space) (h.image_le ..)) (le_iInf₂ fun x α => le_iInf₂ fun β g => ?_)
  grw [iInf₂_le x α, iInf₂_le β g, Frame.box, Lin.Map.image_sup]
  exact sup_le_sup (inf (idle (L.on_K ..)) (h.image_le ..)) (inf (idle L.on_space) (h.image_K_le ..))

private theorem nef_spare (W : ι → ℝ) : IsNef (spare (σ := σ) W) := .pi fun _ => isNef_metric _

private theorem keeps_spare (W : ι → ℝ) (μ : PiLine ι) (w) : ((Cocycle.pi fun a => canonical (W a)) * μ.cocycle w).Keeps (spare (σ := σ) W * μ.weight w) :=
  (Cocycle.Keeps.pi fun _ => keeps_metric _).mul (μ.keeps_weight w)

structure Whole where
  (g c : (κ → ℕ) → Bop K)
  on_g (a) : (g a).On U
  on_c (a) : (c a).On U
  subset : ⋃ a, R.sites a ⊆ U
  g_mul_c {a} : a ≤ D → g a * c a = (A a).op (A a) 1
  maps {a d e s} : a + d = e → e ≤ D → s ∈ (cox σ ι).sec (∑ j, d j • l j) → (A a).Maps (A e) (s w)
  norm_le {a d e s} : a + d = e → e ≤ D → s ∈ (cox σ ι).sec (∑ j, d j • l j) → ‖c e * (A a).op (A e) (s w) * g a‖ ≤ 1

structure Presentation extends Presented (integers K S) (fun a => (cox σ ι).sec (∑ j, a j • l j)) D, Whole A w l D U where
  W : ι → ℝ
  b : (κ → ℕ) → Bop K
  on_b (a) : (b a).On U
  on_op (a c s) : (op a c s).1.On U
  inj {a} {x y : Bop K} : a ≤ D → (b a * x = b a * y ↔ op a a 1 * x = op a a 1 * y)
  range_b (a) : (b a).val.range = (A a).line W w (μ + ∑ j, a j • l j).1
  b_mul {a d c s} : a + d = c → c ≤ D → s ∈ (cox σ ι).sec (∑ j, d j • l j) → b c * op a c s = (A a).op (A c) (s w) * b a
  op_ϖ {a} : a ≤ D → (op a a (cox σ ι).ϖ).1 = op a a 1 * dilate K (-w.1)
  splits (j) : toPresented.Splits (Pi.single j 1) (x j)

structure Coords where
  W : ι → ℝ
  C (a) : (A a).source.Coord (spare W * (μ + ∑ j, a j • l j).1.weight w) U
  same {a} : a ≤ D → ((Cocycle.pi fun a => canonical (W a)) * (μ + ∑ j, a j • l j).1.cocycle w).Same (A a).cocycle

namespace Coords

variable {A w μ l D U} (C : Coords A w μ l D U) {a d c : κ → ℕ} {s t : Scalars σ ι}

def raw (a c : κ → ℕ) (s : Scalars σ ι) : Bop K := (C.C c).read (R.pi.times (s w) (C.C a).vec)

omit [DecidableEq ι] [DecidableEq κ] in
theorem line_add (e : a + d = c) : (μ + ∑ j, c j • l j).1 = (μ + ∑ j, a j • l j).1 + (∑ j, d j • l j).1 := by
  simp only [← e, Pi.add_apply, add_nsmul, sum_add_distrib, AddSubmonoid.coe_add, add_assoc]

include C in
theorem same_add (e : a + d = c) (le : c ≤ D) : (A c).cocycle.Same ((A a).cocycle * (∑ j, d j • l j).1.cocycle w) :=
  (C.same le).symm.trans (by rw [line_add e, Line.add_cocycle, ← mul_assoc]; exact (C.same (le_self_add.trans (e ▸ le))).mul (.refl _))

theorem only_vec (a) : R.pi.only .univ (C.C a).vec = (C.C a).vec := (C.C a).le_vec.1

theorem integralOperator_one (a) : C.raw a a 1 = (C.C a).e := by
  rw [raw, show (1 : Scalars σ ι) w = fun _ _ => 1 from rfl, Cuts.times_const fun _ => 1]; simp [C.only_vec]

theorem integralOperator_uniformizer (a) : C.raw a a (cox σ ι).ϖ = (C.C a).e * dilate K (-w.1) := by
  rw [raw, show R.pi.times ((cox σ ι).ϖ w) = _ from Cuts.times_const .., Module.End.mul_apply, Jets.mul_pow_exponent_eq_dilate_smul w.2.le, map_smul, C.only_vec,
    (C.C a).read_smul_vec]

section

variable (e : a + d = c) (le : c ≤ D) (m : s ∈ (cox σ ι).sec (∑ j, d j • l j))
include e le m

theorem mem : R.pi.times (s w) (C.C a).vec ∈ R.pi.sections (A c).cocycle :=
  (m w).times_mem_sections (.trans (j' := (A c).cocycle) (fun _ => .of_forall fun _ => by ext; simp) (C.same_add e le)) (C.C a).vec_mem

omit le in
theorem bound : R.pi.Le (R.pi.times (s w) (C.C a).vec) (spare C.W * (μ + ∑ j, c j • l j).1.weight w) := by
  rw [line_add e, Line.add_weight, ← mul_assoc]
  refine (m w).le_times_weight ?_ ?_ <;> rw [mul_assoc, ← Line.add_weight, add_zero]; exacts [(C.C a).le_vec, ((nef_spare _).mul (Line.isNef ..)).1]

theorem sectionOperator_smul : op (C.raw a c s) • (C.C c).vec = R.pi.times (s w) (C.C a).vec := (C.C c).read_smul (C.mem e le m) (C.bound e m)

end

include C in
theorem exists_boundary {m} {q : Fin m → _} {ξ} (net : (cox σ ι).IsNet ξ q) {ν : PiLine ι} (wide : ν.Wide (piPolar ι)) (base : μ = ν + ξ)
    (one : ∑ i, d i • l i = ξ) (lt : ∀ I : Finset (Fin m), a + #I • d ≤ D) {f} (z : kos (fun c => R.pi.times (q c w)) f = 0) :
    letI Q (f : Finset (Fin m) → R.pi.Fun) := ∀ I, f I ∈ R.pi.sections (A (a + #I • d)).cocycle ∧
      R.pi.Le (f I) (spare C.W * (μ + ∑ j, (a + #I • d) j • l j).1.weight w)
    Q f → ∃ g, Q g ∧ kos (fun c => R.pi.times (q c w)) g = f := by
  have term (k : ℕ) : ξ.1.term (spare C.W * (ν + (∑ j, a j • l j).1).weight (σ := σ) w) w w k = spare C.W * (μ + ∑ j, (a + k • d) j • l j).1.weight w := by
    rw [line_add rfl]; simp only [Pi.smul_apply, smul_assoc, ← smul_sum, one, AddSubmonoid.coe_add, AddSubmonoidClass.coe_nsmul, base]
    ext i g z : 3; simp only [Pi.mul_apply, Line.term, Line.weight, Line.add_ω, Line.nsmul_ω]; ring
  simp only [← term, ← R.pi.sections_congr (C.same (lt _))]
  exact (net.2 w).koszul_le w.2 w.2 R.pi (ρ := spare C.W * _) (((wide.add_right _).isWide w.2).mul_left (nef_spare _))
    (j := fun k => (Cocycle.pi fun a => canonical (C.W a)) * (μ + ∑ j, (a + k • d) j • l j).1.cocycle w)
    (fun k => by rw [line_add (a := a + k • d) (d := d) (by rw [succ_nsmul, add_assoc]), one, Line.add_cocycle, mul_assoc]) z
    fun k => term k ▸ keeps_spare _ _ _

variable (cu : U.Countable) (sub : ⋃ a, R.sites a ⊆ U)
include cu sub

theorem sectionOperator_mem_integers (e : a + d = c) (le : c ≤ D) (m : s ∈ (cox σ ι).sec (∑ j, d j • l j)) : C.raw a c s ∈ integers K U :=
  ⟨(C.C c).norm_read (C.mem e le m) (C.bound e m), (C.C c).on_read (C.mem e le m) (C.bound e m) cu <| by
    rw [Roots.At.code_times (C.C a).vec_mem, (C.C a).code_vec]; exact ((Roots.At.on_op (m w).1).mono sub).mul (C.C a).on_b⟩

theorem exists_presented (us : U ⊆ S) : ∃ P : Presented (integers K S) (fun a => (cox σ ι).sec (∑ j, a j • l j)) D, (∀ a c s, (P.op a c s).1.On U) ∧
    ∀ {a d c s}, a + d = c → c ≤ D → s ∈ (cox σ ι).sec (∑ j, d j • l j) → P.op a c s = C.raw a c s := by
  have (a c : κ → ℕ) (s) : ∃ r : integers K S, r.1.On U ∧ (C.raw a c s ∈ integers K U → r = C.raw a c s) := by
    by_cases h : C.raw a c s ∈ integers K U; exacts [⟨⟨_, h.1, h.2.mono us⟩, h.2, fun _ => rfl⟩, ⟨0, .zero, (absurd · h)⟩]
  choose r o h using this
  replace h {a d c s} (e : a + d = c) le m := h a c s (C.sectionOperator_mem_integers cu sub e le m)
  refine ⟨⟨r, by simpa using (cox σ ι).one_mem, fun e le m k => Subtype.ext ?_, fun {a d b d' c s t} e f le m k => Subtype.ext ?_⟩, o, h⟩
  · rw [Subring.coe_add, h e le m, h e le k, h e le (add_mem m k), raw, Pi.add_apply, (m w).1.times_add (k w).1]
    exact (C.C _).read_add (C.mem e le m) (C.bound e m) (C.mem e le k) (C.bound e k)
  have lb := le_self_add.trans (f ▸ le)
  rw [Subring.coe_mul, h f le m, h e lb k, h (d := d' + d) (by rw [← f, ← e]; abel) le
    (by simpa only [Pi.add_apply, add_nsmul, sum_add_distrib] using (cox σ ι).mul_mem m k), raw, raw,
    (C.C c).read_mul (C.mem f le m) (C.bound f m), ← map_smul, C.sectionOperator_smul e lb k, Pi.mul_apply, (m w).1.times_mul (k w).1]; rfl

theorem splits {P : Presented (integers K .univ) (fun a => (cox σ ι).sec (∑ j, a j • l j)) D}
    (h : ∀ {a d c s}, a + d = c → c ≤ D → s ∈ (cox σ ι).sec (∑ j, d j • l j) → P.op a c s = C.raw a c s) {j m} {q : Fin m → _}
    (net : (cox σ ι).IsNet (l j) q) {ν : PiLine ι} (wide : ν.Wide (piPolar ι)) (base : μ = ν + l j) : P.Splits (Pi.single j 1) q := fun a le => by
  have one : ∑ i, (Pi.single j 1 : κ → ℕ) i • l i = l j := by simp [Pi.single_apply]
  generalize (Pi.single j 1 : κ → ℕ) = d at *
  have lt (I : Finset (Fin m)) : a + #I • d ≤ D := le_trans (by gcongr; simpa using card_le_univ I) le
  have step {I : Finset (Fin m)} {c} (k : c ∈ I) : a + #(I.erase c) • d + d = a + #I • d := by rw [← card_erase_add_one k, succ_nsmul, add_assoc]
  have ms (c) := one ▸ (cox σ ι).net_mem net c
  set e := Matrix.diagonal fun I : Finset (Fin m) => P.op (a + #I • d) (a + #I • d) 1
  let f (x : Finset (Fin m) → integers K .univ) (I) := op (x I).1 • (C.C (a + #I • d)).vec
  have ev (x I) : (e.mulVec x I).1 = (C.C (a + #I • d)).e * x I := by
    rw [Matrix.mulVec_diagonal, Subring.coe_mul, h (add_zero _) (lt I) P.one_mem, integralOperator_one]
  have inj {x y} : f x = f y ↔ e.mulVec x = e.mulVec y := by simp only [funext_iff, f, Label.Source.Coord.smul_vec_inj, Subtype.ext_iff, ev]
  have key (x) : f ((P.koszul a d q).mulVec x) = kos (fun c => R.pi.times (q c w)) (f x) := funext fun I => by
    simp only [f, Matrix.mulVec, dotProduct, Presented.koszul, Matrix.of_apply, sum_mul]
    rw [sum_comm]; simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, AddSubmonoidClass.coe_finsetSum, op_sum, sum_smul]
    refine sum_congr rfl fun c k => ?_
    rw [smul_mul_assoc, AddSubgroupClass.coe_zsmul, op_smul, smul_assoc, Subring.coe_mul, op_mul, mul_smul, h (step k) (lt I) (ms c),
      C.sectionOperator_smul (step k) (lt I) (ms c), map_smul]
  have ed : e * P.koszul a d q = P.koszul a d q := Matrix.ext fun I J => by
    rw [Matrix.diagonal_mul, Presented.koszul, Matrix.of_apply, mul_sum]
    refine sum_congr rfl fun c k => ?_
    split_ifs with o; exacts [by rw [← o, mul_smul_comm, ← P.op_mul (step k) (add_zero (a + #I • d)) (lt I) P.one_mem (ms c), one_mul], mul_zero _]
  have f0 : f 0 = 0 := by ext1; simp [f]
  refine (exists_homotopy card (d := P.koszul a d q) (e := e) (Matrix.ext_iff_mulVec.2 fun x => ?_) ?_ ed ?_ (fun I J o => ?_) fun x ex z => ?_).imp fun h k => ⟨h, k⟩
  · nth_rw 1 [← ed, mul_assoc, ← Matrix.mulVec_mulVec, inj (y := 0) |>.1]; · simp
    rw [← Matrix.mulVec_mulVec, key, key, f0]; exact kos_kos (fun c c' => (ms c w).1.commute_times (ms c' w).1) _
  · refine Matrix.ext fun I J => ?_; rw [Matrix.mul_diagonal, Presented.koszul, Matrix.of_apply, sum_mul]
    refine sum_congr rfl fun c k => ?_
    split_ifs with o; exacts [by rw [← o, smul_mul_assoc, ← P.op_mul (add_zero _) (step k) (lt I) (ms c) P.one_mem, mul_one], zero_mul _]
  · simp only [e, Matrix.diagonal_mul_diagonal, ← P.op_mul (add_zero _) (add_zero _) (lt _) P.one_mem P.one_mem, mul_one]
  · exact sum_eq_zero fun c k => ite_eq_right (by rintro rfl; exact (card_erase_lt_of_mem k).not_ge o)
  obtain ⟨g, k, eq⟩ := C.exists_boundary net wide base one lt (f := f x) (by rw [← key, z, f0]) fun I =>
    ⟨Submodule.smul_mem _ _ (C.C _).vec_mem, (C.C _).le_vec.smul_int (x I).2.1⟩
  refine ⟨fun I => ⟨_, (C.C _).norm_read (k I).1 (k I).2, on_univ _⟩, ?_⟩
  rw [← ed, ← Matrix.mulVec_mulVec, ← ex, ← inj, key, ← eq]
  exact congrArg _ (funext fun I => (C.C _).read_smul (k I).1 (k I).2)

end Coords

variable {A w μ l D x} {W : ι → ℝ}

theorem exists_coords (same : ∀ a ≤ D, (A a).Holds W w (μ + ∑ j, a j • l j).1) {V : Set Site} (c : V.Countable)
    (d : Disjoint (⋃ a, R.sites a) V) : ∃ U : Set Site, U.Countable ∧ Disjoint U V ∧ ⋃ a, R.sites a ⊆ U ∧ ∃ C : Coords A w μ l D U, C.W = W := by
  have C (a : κ → ℕ) := ((A a).source.nonempty_coord (ρ := spare W * _) ((nef_spare W).mul ((μ + ∑ j, a j • l j).1.isNef w)) c (d.mono_left (A a).sites_subset)).some
  choose B sb cb ob using fun a => (C a).on_b.exists_countable
  choose E se ce oe using fun a => (C a).on_e.exists_countable
  have sub (a : κ → ℕ) := Set.subset_union_of_subset_right (Set.subset_iUnion (fun a => B a ∪ E a) a) (⋃ a, R.sites a)
  exact ⟨_, (Set.countable_iUnion R.countable).union (Set.countable_iUnion fun a => (cb a).union (ce a)),
    d.union_left (Set.disjoint_iUnion_left.2 fun a => Set.subset_compl_iff_disjoint_right.1 (Set.union_subset (sb a) (se a))), le_sup_left,
    ⟨W, fun a => { C a with on_b := (ob a).mono (le_sup_left.trans (sub a)), on_e := (oe a).mono (le_sup_right.trans (sub a)) },
      fun h => (same _ h).same.symm⟩, rfl⟩

theorem exists_above (μ : admissible ι) : ∃ π : admissible ι, π.1.factor = μ.1.factor ∧ (∀ g z, 0 < π.1.ω g z) ∧ ∀ g z, μ.1.ω g z ≤ π.1.ω g z :=
  let ⟨_, m, e, p⟩ := Relations.exists_positive μ.2
  ⟨⟨_, sup_mem_admissible e m⟩, e, fun g z => lt_sup_of_lt_left (p g z), fun _ _ => le_sup_right⟩

theorem exists_whole (same : ∀ a ≤ D, (A a).Holds W w (μ + ∑ j, a j • l j).1) {V : Set Site} (c : V.Countable)
    (d : Disjoint (⋃ a, R.sites a) V) : ∃ U : Set Site, U.Countable ∧ Disjoint U V ∧ ∀ U', U ⊆ U' → Nonempty (Whole A w l D U') := by
  choose π eq pos le using exists_above (ι := ι)
  have fac (a : κ → ℕ) : (∑ j, a j • π (l j)).1.factor = (∑ j, a j • l j).1.factor := by ext; simp [eq]
  obtain ⟨U, cu, du, sub, C, -⟩ := exists_coords (W := W) (A := A) (w := w) (D := D) (μ := π μ) (l := fun j => π (l j))
    (fun a h => ⟨(same a h).le, (same a h).same.trans <| .mul (.refl _) fun _ => .of_forall fun _ => by
      ext; simp only [Line.cocycle_toFun, AddSubmonoid.coe_add, Line.add_factor, eq, fac]⟩) c d
  have up {d : κ → ℕ} {s : Scalars σ ι} (m : s ∈ (cox σ ι).sec (∑ j, d j • l j)) : s ∈ (cox σ ι).sec (∑ j, d j • π (l j)) := fun w =>
    one_mul (s w) ▸ (m w).trans (IsPower.of_le (fac d).symm fun g z => by simp; gcongr; apply le).1
  have maps {a d c : κ → ℕ} {s : Scalars σ ι} (e : a + d = c) (h : c ≤ D) (m : s ∈ (cox σ ι).sec (∑ j, d j • l j)) : (A a).Maps (A c) (s w) :=
    .of_isSect (up m w) (.trans (j' := (A c).cocycle) (fun _ => .of_forall fun _ => by ext; simp) (C.same_add e h))
  have (a : κ → ℕ) : ∃ c : Bop K, c.On U ∧ (C.C a).e * c = c ∧ (a ≤ D → (C.C a).b * c = (A a).source.proj) := by
    by_cases h : a ≤ D; swap; · exact ⟨0, by simp [h]⟩
    obtain ⟨t, k⟩ := R.pi.exists_le_of_mem (A a).source.sec_mem ((IsMetric.pi fun a => isMetric_metric (C.W a)).mul <|
      (Line.isMetric_ω (π μ + ∑ j, a j • π (l j)).1 fun g z => by simp [pos, prod_pos]).power (.expo w)) ((keeps_spare _ _ _).same (C.same h))
    have m := Submodule.smul_mem _ (op (dilate K (-t))) (A a).source.sec_mem
    replace k : R.pi.Le (op (dilate K (-t)) • (A a).source.sec) (spare C.W * (π μ + ∑ j, a j • π (l j)).1.weight w) :=
      (k.smul (norm_dilate (-t)).le).trans fun i g z => by simp [Line.weight, ← mul_assoc, ← size_add]
    have o (t : ℝ) : (dilate K t).On U := on_scalarOp ..
    have code : (A a).source.code (op (dilate K (-t)) • (A a).source.sec) = (A a).source.proj * dilate K (-t) := map_smul ..
    exact ⟨_, ((C.C a).on_read m k cu (code ▸ ((A a).source.on_proj.mono ((A a).sites_subset.trans sub)).mul (o _))).mul (o t),
      by rw [← mul_assoc, (C.C a).e_mul_read], fun _ => by rw [← mul_assoc, (C.C a).b_mul_read m k, code, mul_assoc, ← dilate_add]; simp⟩
  choose c oc ec bc using this
  refine ⟨U, cu, du, fun U' s => ⟨(C.C · |>.b), c, fun a => (C.C a).on_b.mono s, fun a => (oc a).mono s, sub.trans s, fun h => (bc _ h).trans Roots.At.op_one.symm,
    maps, fun {a d b t} e h m => le_of_eq_of_le (congrArg norm ?_) (C.sectionOperator_mem_integers cu sub e h (up m)).1⟩⟩
  rw [← ec, mul_assoc, mul_assoc, Coords.raw, ← (C.C b).e_mul_read, ← (C.C b).inj, (C.C b).b_mul_read (C.mem e h (up m)) (C.bound e (up m)), ← mul_assoc, bc b h,
    ← mul_assoc, (maps e h m).proj_mul_op, Roots.At.code_times (C.C _).vec_mem, (C.C _).code_vec]

theorem exists_presentation (same : ∀ a ≤ D, (A a).Holds W w (μ + ∑ j, a j • l j).1) (net : ∀ j, (cox σ ι).IsNet (l j) (x j))
    (base : ∀ j, ∃ ν : PiLine ι, ν.Wide (piPolar ι) ∧ μ = ν + l j) {V : Set Site} (c : V.Countable) (d : Disjoint (⋃ a, R.sites a) V) :
    ∃ U : Set Site, U.Countable ∧ Disjoint U V ∧ ∃ S₀ : Set Site, S₀.Countable ∧ ∀ S, S₀ ⊆ S → ∃ p : Presentation A w μ l D x U S, p.W = W := by
  obtain ⟨U, cu, du, sub, C, rfl⟩ := exists_coords same c d
  obtain ⟨U', cu', du', whole⟩ := exists_whole same c d
  obtain ⟨Q, -, q⟩ := C.exists_presented .univ cu sub le_top
  choose S₀ c₀ h using fun j => (base j).elim fun _ b => (C.splits cu sub q (net j) b.1 b.2).exists_sites fun c => by
    simpa [Pi.single_apply] using (cox σ ι).net_mem (net j) c
  refine ⟨U ∪ U', cu.union cu', du.union_left du', U ∪ ⋃ j, S₀ j, cu.union (Set.countable_iUnion c₀), fun S s => ?_⟩
  obtain ⟨P, on, p⟩ := C.exists_presented S cu sub (le_sup_left.trans s)
  have one {a} (le : a ≤ D) := (p (add_zero a) le P.one_mem).trans (C.integralOperator_one a)
  refine ⟨⟨P, (whole _ le_sup_right).some, C.W, (C.C · |>.b), (C.C · |>.on_b.mono le_sup_left), (on · · · |>.mono le_sup_left),
    fun le => one le ▸ (C.C _).inj, (C.C · |>.range_b), fun e le m => ?_, fun le => ?_,
    fun j => h j S ((Set.subset_iUnion S₀ j).trans (le_sup_right.trans s)) P fun e le m => (p e le m).trans (q e le m).symm⟩, rfl⟩
  · rw [p e le m, Coords.raw, (C.C _).b_mul_read (C.mem e le m) (C.bound e m), Roots.At.code_times (C.C _).vec_mem, (C.C _).code_vec]
  · rw [one le, p (add_zero _) le (by simpa using (cox σ ι).ϖ_mem), C.integralOperator_uniformizer]

end SteinbergRankThree.Picard
