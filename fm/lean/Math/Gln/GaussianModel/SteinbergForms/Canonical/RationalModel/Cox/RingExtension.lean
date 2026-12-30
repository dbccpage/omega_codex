import Gln.GaussianModel.SteinbergForms.Crossing.Gauge.Main
import Gln.GaussianModel.SteinbergForms.Lifting.AbsoluteField.PackedTestNumber

namespace SteinbergForms.Lifting

open GaussianFoundations GaussianFoundations.Galois RankTwoForms ValuedField Filter Topology Nets Finset Degrees

noncomputable section

variable {K K' : Lin} [Tensor K] [ValuedField K] [Tensor K'] [ValuedField K'] {ι κ I : Type} [Fintype κ] [DecidableEq κ] {n W W' : ℕ} {A A' C : Nets κ n}
  {S : ι → A.Parts} {S' : ι → A'.Parts} {T : ι → C.Parts} {σ : (κ → ℕ) → Type} [∀ a, Finite (σ a)] {R : Rep K A.degrees σ} {R' : Rep K A'.degrees σ} {ρ : Rep K C.degrees σ}
  {ν : Sides ι κ} {l : Filter I} {x : ℝ} {V : ∀ a, K.Sub (σ a)}

set_option linter.unusedSectionVars false

variable (S T R ρ) in
structure Rep.Extends where
  φ : A.B →+* C.B
  mem {a : κ → ℕ} {s : A.B} : s ∈ A.sec a → φ s ∈ C.sec a
  w : κ → Fin n → C.Bˣ
  ratio (k i) : w k i * φ (A.x k i) = C.x k i
  comm (k i j) : Commute (w k i) (w k j) ∧ Commute (φ (A.x k i)) (w k j)
  w_mem (k i) : (w k i).1 ∈ C.sec 0 ∧ (w k i)⁻¹.1 ∈ C.sec 0
  ϖ (i : ι) : ∃ r ∈ C.sec 0, φ (S i).ϖ = (T i).ϖ * r
  ideal {i p a} {s : A.B} : s ∈ (S i).ideal p a → φ s ∈ (T i).ideal p a
  act_eq {a b : κ → ℕ} {s : A.B} : s ∈ A.hom a b → ρ.act a b (φ s) = R.act a b s

theorem Piece.Tends.functional [Finite ι] [NeZero n] {F : Functional S ν W} {F' : Functional S ν W'} (long : F.IsLong) (long' : F'.IsLong) {M : I → Piece K S}
    (h : Piece.Tends F l M x) : Piece.Tends F' l M x := by
  obtain ⟨c, unique⟩ := Functional.unique.{1} ι κ n (W ⊔ W')
  refine ⟨h.1, h.2.congr_dist (squeeze_zero (g := fun i => c * (M i).defect c + W * (M i).defect W + W' * (M i).defect W') (by simp) (fun i => ?_)
    (by simpa using (((h.1 c).const_mul (c : ℝ)).add ((h.1 W).const_mul (W : ℝ))).add ((h.1 W').const_mul (W' : ℝ))))⟩
  have t (c : ℕ) := ((M i).lattice.tends.defect c).const_mul (c : ℝ)
  refine ge_of_tendsto (((t c).add (t W)).add (t W')) ((eventually_gt_atTop 0).mono fun θ pos => ?_)
  have a := abs_le.1 ((M i).abs_number_sub_le long pos)
  have b := abs_le.1 ((M i).abs_number_sub_le long' pos)
  have c := abs_le.1 (unique (F.mono le_sup_left) (F'.mono le_sup_right) ((M i).adic.tors (P := (M i).lattice.cut θ) fun _ => le_rfl))
  simp only [id, Real.dist_eq, abs_le] at c ⊢
  exact ⟨by linear_combination a.1 + b.2 + c.1 / θ, by linear_combination a.2 + b.1 + c.2 / θ⟩

namespace Rep.Extends

variable (f : R.Extends S T ρ)

theorem mem_hom {a b s} (m : s ∈ A.hom a b) : f.φ s ∈ C.hom a b := by
  obtain rfl | ⟨d, e, m⟩ := Forms.hom_cases m
  exacts [by simp, Forms.mem_hom (f.mem m) e]

include f in
theorem act_one (a) : ρ.act a a 1 = R.act a a 1 := by simpa using f.act_eq (A.degrees.one_mem a)

include f in
theorem stable (s : ρ.Stable V) : R.Stable V := ⟨fun m k => f.act_eq m ▸ s.mem (f.mem_hom m) k, fun k => f.act_one _ ▸ s.one k⟩

def hom : A.Hom C (.id _) 1 := ⟨f.φ, f.mem, fun l => by
  have central (e s) : Commute (C.grid.mono e) s := C.grid.mono_comm e s
  refine ⟨⟨fun i _ => Forms.mem_hom (f.mem (A.x_mem l i)) (Pi.single_add ..).symm, fun _ _ => (A.x_comm ..).map _⟩, fun i =>
    ⟨Pi.single (i l) (f.w l (i l) * C.grid.mono (Function.update (fun c => Pi.single (i c) 1) l 0)), ?_, fun _ _ => ?_, fun c j _ => ?_⟩⟩
  · simp only [Pi.single_apply (i l) (_ * _), mul_ite, mul_zero, sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← mul_assoc, (f.comm ..).2.eq, f.ratio, ← pow_one (C.x l _)]
    erw [← C.grid.mono_single, ← Grid.mono_add, Grid.pure]; congr 1; funext c; by_cases h : c = l <;> simp [h]
  all_goals rw [Pi.single_apply]; split
  exacts [(f.comm ..).2.symm.mul_left (central ..), .zero_left _, C.degrees.mul_mem (Forms.mem_hom (f.w_mem ..).1 (add_zero _)) (by
    convert C.grid.mono_mem _ _ using 2; exact funext fun c => by by_cases h : c = l <;> simp [Grid.deg_apply, h]), zero_mem _]⟩

theorem defect_eq (s : ρ.Stable V) (W) : A.defect W (f.stable s).mod = C.defect W s.mod := by
  rw [defect_of_ranks (c := 1) (N := s.mod.comap A.degrees f.φ (fun a => a) f.mem_hom) (funext fun m => ?_), one_mul]
  · refine sum_congr rfl fun a _ => sum_congr rfl fun k _ => ?_
    rw [← funext (f.ratio k), Mod.homology_units s.mod ⟨fun i _ => Forms.mem_hom (f.mem (A.x_mem k i)) (by simp [Pi.single_add, add_assoc]),
      fun _ _ => (A.x_comm ..).map _⟩ (f.comm k · · |>.1) (f.comm k · · |>.2) fun i _ => ⟨Forms.mem_hom (f.w_mem k i).1, Forms.mem_hom (f.w_mem k i).2⟩]
    rfl
  · rw [one_smul]
    refine .trans ?_ (congrFun s.pair.ranks_mod ⟨m.src, m.tgt, (f.φ <| m.entry · ·), fun i j => f.mem_hom (m.mem i j)⟩).symm
    simp only [Rep.Pair.ranks_mod, Rep.ranks, fun i j => f.act_eq (m.mem i j)]

include f in
theorem exists_functional [Finite ι] [NeZero n] {F : Functional S ν W} (long : F.IsLong) : ∃ (W' : _) (F' : Functional T ν W'), F'.IsLong ∧
    ∀ V, F'.number (C.degrees.depthRanks ρ.act V) = F.number (A.degrees.depthRanks R.act V) := by
  obtain ⟨W', h⟩ := Functional.comap ι κ n W ι κ n 1 (.id _)
  obtain ⟨F', k, same⟩ := h F (S' := T) f.hom id fun i => ⟨⟨1, by rw [pow_one]; exact f.ϖ i⟩, f.ideal⟩
  refine ⟨W', F', k long, fun V => congrArg (limsup · atTop) (funext fun θ => congrArg (· / θ) ((same _).trans (congrArg F (funext fun m => ?_))))⟩
  have : f.hom.block m = ⟨m.src, m.tgt, (f.φ <| m.entry · ·), fun i j => f.mem_hom (m.mem i j)⟩ := by simp only [Nets.Hom.block, zero_add]; rfl
  rw [Function.comp, this]; simp only [depthRanks, fun i j => f.act_eq (m.mem i j)]

theorem tends [Finite ι] [NeZero n] (f' : R'.Extends S' T ρ) {r : R.IsAdic S} (r' : R'.IsAdic S') (adic : ρ.IsAdic T) {F : Functional S ν W} {F' : Functional S' ν W'}
    (long : F.IsLong) (long' : F'.IsLong) {Q : I → _} (s : ∀ i, ρ.Stable (Q i)) (h : Piece.Tends F l (fun i => ⟨r, f.stable (s i)⟩) x) :
    Piece.Tends F' l (fun i => ⟨r', f'.stable (s i)⟩) x := by
  obtain ⟨⟨_, G, g, e⟩, _, G', g', e'⟩ := And.intro (f.exists_functional long) (f'.exists_functional long')
  have := Piece.Tends.functional g g' (M := fun i => ⟨adic, s i⟩) ⟨fun W => (h.1 W).congr fun i => f.defect_eq (s i) W, h.2.congr fun _ => (e _).symm⟩
  exact ⟨fun W => (this.1 W).congr fun i => (f'.defect_eq (s i) W).symm, this.2.congr fun _ => e' _⟩

end Rep.Extends

variable {u : SitedFieldEmbedding K K'}

theorem Rep.stable_map_iff : (R.map u.toHom).Stable (u <| V ·) ↔ R.Stable V := ⟨fun h => Rep.stable_iff.2 ((Rep.stable_iff.1 h).imp
  (fun h a b s m => u.le_iff.1 (by simpa using h a b s m)) fun h a => u.le_iff.1 (by simpa using h a)), (·.map u.toHom)⟩

theorem Piece.tends_map (v : IsScalingEmbedding u 1) (r : R.IsAdic S) (r' : (R.map u.toHom).IsAdic S) {F : Functional S ν W} {Q : I → _} (s : ∀ i, R.Stable (Q i)) :
    Piece.Tends F l (fun i => ⟨r', (s i).map u.toHom⟩) x ↔ Piece.Tends F l (fun i => ⟨r, s i⟩) x := by
  have e (V : ∀ a, K.Sub (σ a)) : A.degrees.depthRanks (R.map u.toHom).act (u.toHom <| V ·) = A.degrees.depthRanks R.act V := funext₂ fun θ m => by
    have l := (act_mono _ (lat_le_ball (.sigma fun i => V (m.src i)))).trans
      (Field.blockMap_integral (f := fun i j => R.act (m.src i) (m.tgt j) (m.entry i j)) fun i j => r.integral (m.mem i j))
    refine .trans ?_ ((v.len_mod (w := l.trans_within (show (ball 0 : K.Mod _) ≲ ball θ by simp))).trans (div_one _))
    rw [act_eq_relImage, GaussianFoundations.Hom.map_relImage, v.mod_sub, GaussianFoundations.Hom.map_graph, ← act_eq_relImage, v.mod_lat, v.mod_ball, div_one]
    erw [onMap_blockMap u.toHom, hom_sigma u.toHom]; rfl
  have d (i W) : Piece.defect ⟨r', (s i).map u.toHom⟩ W = Piece.defect ⟨r, s i⟩ W :=
    tendsto_nhds_unique_of_eventuallyEq ((r'.lattice ((s i).map u.toHom)).tends.defect W) ((r.lattice (s i)).tends.defect W) ((eventually_ge_atTop 0).mono fun θ p => by
      simp only [← Nets.defectOf_ranks, (r.lattice (s i)).ranks_cut p, (r'.lattice ((s i).map u.toHom)).ranks_cut p, ← e])
  simp only [Piece.Tends, d, Piece.number, ← e]

end

end SteinbergForms.Lifting
