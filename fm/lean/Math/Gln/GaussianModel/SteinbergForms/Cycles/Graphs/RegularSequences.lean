import Gln.GaussianModel.SteinbergForms.Cycles.Graphs.StepWeightPowers
import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.Lamination.ForestModule
import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.Module.NegativeTwist

namespace SteinbergForms.Scalar.Equations
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergForms.Lam Filter Topology Function Finset
open SteinbergRankThree (AdicField Bop)
open SteinbergRankThree.Picard (IsTimes IsNet)
open Graphs (edges Powers)
open scoped NNReal

noncomputable section

variable {K : Lin} [Tensor K] [ValuedField K]

theorem cdim_eq_zero_of_koszul_solvable {M : Type} [AddCommGroup M] [Module (Bop K)ᵐᵒᵖ M] {l} {y : Fin l → Endo K M} {A : Finset (Fin l) → ComplexSubmodule K M} {B : ComplexSubmodule K M}
    (h : ∀ f : _ → M, (∀ s, f s ∈ A s) → (∀ s, kos y f s ∈ B) → ∀ᶠ d in denominators K, ∃ x : _ → M, ∀ s, x s ∈ A s ∧ MulOpposite.op d • f s - kos y x s ∈ B) (k) :
    cubeCohomologyDim y A (fun _ => B) k = 0 := by
  refine Almost.of_eventually fun f ⟨a, z⟩ => (h (fun s => if #s = k then f s else 0) (fun s => by split; exacts [a s trivial, zero_mem _]) fun s => ?_).mono
    fun c ⟨x, b⟩ => mem_sup_map.2 ⟨x, fun s _ => (b s).1, fun s e => by simpa only [e.out, ite_true] using! (b s).2⟩
  by_cases c : #s = k + 1
  · convert! z s c using 1
    exact sum_congr rfl fun i m => by have := card_erase_add_one m; simp only [ite_eq_left (by omega : #(s.erase i) = k)]
  · exact kos_mem fun i m => by have := card_erase_add_one m; simp [show ¬#(s.erase i) = k by omega]

theorem isAxes_of_isAxes [SteinbergRankThree.Datum] {P ι X Y : Type} [Leaf P] {θ : ι → P → ℝ≥0} {S} {f : P → X} {k : P → Y} (h : IsAxes θ S f)
    (l : ∀ y z, f y = f z → k y = k z) : IsAxes θ S k := h.imp fun _ h x m => by
  obtain ⟨Q, i, B, φ, h⟩ := h x m
  exact ⟨Q, i, B, φ, ⟨h.1.1, fun z y => l _ _ (h.1.2 z y)⟩, h.2⟩

variable [SteinbergForms.Datum] {σ : Scale} [AdicField σ K] {V E E' ι : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype E'] [Fintype ι]
  (S : Variety K 𝔾 Lam.Point) (R : Minors.Roots K V) (g : V → 𝔾) (F : Forest 𝔾 V E) (n : V → Fin 2 → ℕ) (r : (V → LeafGroup) → (V → Hs₂) → ℝ≥0) (μ : Minors.PiLine V)

def power (t : ℝ) : R.pi.Sub := R.pi.vanish fun i g z => r g z ^ expo t i

def price : V → Width := Lam.rate • fun a j => (n a j : ℝ)

omit [Fintype V] [DecidableEq V] in
theorem price_regularSequenceWidth_nonneg : 0 ≤ price n := smul_nonneg Lam.rate_pos.le fun _ _ => Nat.cast_nonneg _

def Raises (u : ℝ) (f : functions σ V) : Prop := ∀ t ≥ 0, ∀ s ∈ power R r t, R.pi.times f.1 s ∈ power R r (t + u)

def graded : Mod K R.pi.Fun ((V → Width) × ℝ) :=
  ⟨fun v => ⨆ _ : 0 ≤ v.2, coxTopSubspace R (v.1 + v.2 • price n) ⊓ power R r v.2, fun _ => null R (edges F) (cells g F), {v | v.1 ∈ (mod S R g F).dom ∧ 0 < v.2}⟩

variable {S R g F n r μ} {a b : V}

theorem graded_eq {v : (V → Width) × ℝ} (p : 0 ≤ v.2) : (graded S R g F n r).A v = coxTopSubspace R (v.1 + v.2 • price n) ⊓ power R r v.2 := iSup_pos p

variable (P : Powers σ a b n r μ)

include P in
theorem raises_zero (f) : Raises R r 0 f := fun t _ _ m => (add_zero t).symm ▸ Graphs.times_mem_vanish f.2 (P.isWeight.power (.expo t)) m

variable (R) in
@[reducible] def rees : Cox K R.pi.Fun ((V → Width) × ℝ) where
  k := ℚ_[SteinbergRankThree.ℓ]
  R := functions σ V
  uncountable := (cox R).uncountable
  act := (cox R).act
  Deg v f := 0 ≤ v ∧ HasWidth (v.1 + v.2 • price n) f.1 ∧ Raises R r v.2 f
  IsNet v q := v.2 = 0 ∧ (cox R).IsNet v.1 q ∨ v.1 = 0 ∧ 0 < v.2 ∧ IsNet μ v.2 fun c => (q c).1
  nonneg h := h.1
  one := ⟨le_rfl, by simpa using! (cox R).one, raises_zero P _⟩
  const t := ⟨le_rfl, by simpa using! (cox R).const t, raises_zero P _⟩
  mul {v w f k} x y := ⟨add_nonneg x.1 y.1, by rw [Prod.fst_add, Prod.snd_add, add_smul, add_add_add_comm]; exact x.2.1.mul y.2.1 f.2 k.2, fun t p s m => by
    rw [Subalgebra.coe_mul, (isTimes f).times_mul k.2, Prod.snd_add, ← add_assoc, add_right_comm]; exact x.2.2 _ (add_nonneg p y.1.2) _ (y.2.2 t p s m)⟩
  net {_ v q} h f m := by
    obtain ⟨z, h⟩ | ⟨z, p, h⟩ := h
    · have k := (cox R).net h f m; exact ⟨⟨k.1, z.ge⟩, by simpa [z] using! k, z ▸ raises_zero P _⟩
    have k : SteinbergRankThree.Picard.IsSect 0 μ v.2 ≤ fun f => ∀ γ g, IsNull fun i z => f i g z - bundle σ (v.2 • price n) γ i z * f i (γ⁻¹ • g) (γ⁻¹ • z) := fun f k γ g =>
      (k.smul γ g).congr ((P.same v.2 γ).mono fun i e => by
        rw [bundle, show Lam.rate⁻¹ • v.2 • price n = fun a j => n a j * v.2 by have := Lam.rate_pos; ext; simp [price]; field, ← e]; simp)
    have o := smul_nonneg p.le (price_regularSequenceWidth_nonneg n)
    refine ⟨⟨z.ge, p.le⟩, ?_⟩
    rw [z, zero_add]
    induction m using Submodule.span_induction with
    | mem _ m =>
      obtain ⟨c, rfl⟩ := m
      obtain ⟨ω, met, eq⟩ := P.eq
      refine ⟨⟨o, k _ (h.power c).1⟩, fun t t₀ s ⟨τ, w, l⟩ => ⟨_, w.mul (met.1.power (.expo v.2)), (isTimes _).le_times l (w.mul (P.isWeight.power (.expo t))) fun R g => ?_⟩⟩
      filter_upwards [(h.power c).1.mem R g, scaledExponent_add t₀ p.le] with i l e z r
      grw [l z r, eq, e]; exact le_of_eq (by ring)
    | zero => exact ⟨⟨o, k _ .zero⟩, by simp [Raises]⟩
    | add f k _ _ x y =>
      refine ⟨⟨o, fun γ g => ((x.1.smul γ g).add (y.1.smul γ g)).congr (.of_forall fun i => funext fun z => ?_)⟩, fun t p s m => ?_⟩
      · simp only [Subalgebra.coe_add, Pi.add_apply]; ring
      · rw [Subalgebra.coe_add, (isTimes f).times_add k.2]; exact add_mem (x.2 t p s m) (y.2 t p s m)
    | smul c f _ x =>
      refine ⟨by simpa [Algebra.smul_def] using (HasWidth.const c).mul x.1 ((functions σ V).algebraMap_mem c) f.2, fun t t₀ s m => ?_⟩
      rw [Algebra.smul_def, Subalgebra.coe_mul, (isTimes _).times_mul f.2]
      exact Graphs.times_mem_vanish (isTimes _) (P.isWeight.power (.expo _)) (x.2 t t₀ s m)

variable (S F a b) in
structure Parts : Prop where
  small (k) : S.Small (F.cell k)
  axes (δ : E → D'ˣ) (A) : IsAxes (uncurry fun k => (edges F k).dist (δ k)) A fun z => (z a, z b)

theorem isMod_graded : (rees R P).IsMod (graded S R g F n r) := by
  have le (v) : (graded S R g F n r).A v ≤ coxTopSubspace R _ := iSup_le fun _ => inf_le_left
  have k := isMod (S := S) (R := R) (g := g) (F := F)
  refine ⟨fun v f w s d m => ?_, fun _ _ _ _ d => k.bot (w := 0) d.2.1, fun _ => k.full 0, fun v => dim_ne_top_of_le (k.finite _) (le v), fun m => k.unit (le _ m)⟩
  by_cases p : 0 ≤ w.2
  · rw [graded_eq p] at m; rw [graded_eq (add_nonneg p d.1.2), Prod.fst_add, Prod.snd_add, add_smul, add_add_add_comm]
    exact ⟨cox_acts_scalarSections d.2.1 m.1, d.2.2 _ p s m.2⟩
  · rw [show s = 0 by simpa [graded, p] using m, map_zero]; exact zero_mem _

set_option maxHeartbeats 500000 in
theorem good_graded (h : IsLam S) (k : Parts S F a b) : (rees R P).Good (graded S R g F n r) := by
  have M := isMod_graded (S := S) (R := R) (g := g) (F := F) P
  refine ⟨M, fun _ _ l m => ⟨upper_dom l.1 m.1, m.2.trans_le l.2⟩, fun {l v w q} net m j => ?_⟩
  have d (c) := (rees R P).net net _ (Submodule.subset_span ⟨c, rfl⟩)
  have cube {A} (a : (rees R P).Acts A) : IsCube (fun c => (rees R P).act (q c)) fun s => A (w + ∑ _ ∈ s, v) :=
    ⟨fun _ _ => (Commute.all ..).map _, (a.stable (x := fun c _ => q c) (fun c _ => d c) w).mem 0⟩
  have p := ((rees R P).net net 0 (zero_mem _)).1
  have wide : Graphs.Roomy (Lam.rate⁻¹ • w.1) (edges F) (cells g F) :=
    ⟨Graphs.isForest_edges F, fun _ => ⟨_, rfl⟩, fun e => (h.sparse (k.small e) _ _ _).mono le_sup_right le_rfl, fun a => h.lt (m.1 a) le_sup_right⟩
  have root {f : σ → ℝ≥0 → ℝ≥0} (w : IsWeight fun i g z => f i (r g z)) : Graphs.Rooted (edges F) fun i g z => f i (r g z) := ⟨w, fun δ A =>
    isAxes_of_isAxes (k.axes δ A) fun y z e => by funext i g; rw [P.congr g (y := y) (z := z) (Prod.mk.inj e).1 (Prod.mk.inj e).2]⟩
  have eq (k : ℕ) : (graded S R g F n r).A (w + k • v) =
      R.pi.sections (Graphs.bundle (Lam.rate⁻¹ • w.1 + (fun a j => n a j * (w.2 + k * v.2)) + k • Lam.rate⁻¹ • v.1)) ⊓ power R r (w.2 + k * v.2) := by
    have o : 0 ≤ w + k • v := add_nonneg ⟨nonneg_of_dom m.1, m.2.le⟩ (nsmul_nonneg p k)
    rw [graded_eq o.2, scalarSections_eq_sec_of_nonneg (add_nonneg o.1 (smul_nonneg o.2 (price_regularSequenceWidth_nonneg n)))]
    exact congrArg₂ (fun w t => sec R w ⊓ power R r t) (by have := Lam.rate_pos; ext; simp [price]; field) (by simp)
  rw [← multiCubeCohomologyDim_one (cube M.top) (cube M.bot)]; simp only [sum_const]
  refine cdim_eq_zero_of_koszul_solvable (fun f => ?_) j
  obtain ⟨z, n', u, o, e, net⟩ | ⟨z, o, net⟩ := net
  · exact wide.koszul_plain R.pi net o m.2.le P.1 (root (f := fun i x => x ^ expo w.2 i) (P.isWeight.power (.expo _)))
      (A := fun k => (graded S R g F n r).A (w + k • v)) (fun k => by rw [eq, e, z, mul_zero, add_zero, power]) f
  · refine wide.koszul_beside R.pi net o m.2 le_rfl P.1 (Graphs.hasIdeal_canons 0)
      (fun t => root (f := fun i x => 1 ^ expo 0 i * x ^ expo t i) (by simpa using P.isWeight.power (.expo t))) (A := fun k => (graded S R g F n r).A (w + k • v)) (fun k => ?_) f
    simp only [eq, z, smul_zero, add_zero, mul_zero, one_pow, one_mul, power]
    exact congrArg (fun w => R.pi.sections (Graphs.bundle w) ⊓ _) (by ext; simp)

theorem free_plain {A : Set (functions σ V)} {v} (h : (cox R).Free A v) : (rees R P).Free A (v, 0) := fun T c k => by
  have deg {v f} (d : (cox R).Deg v f) : (rees R P).Deg (v, 0) f := ⟨⟨d.1, le_rfl⟩, by simpa using! d, raises_zero P _⟩
  refine (h ((fun p => (⟨(p.1.A ⟨·, p.2.2⟩), (p.1.B ⟨·, p.2.2⟩), {w | (w, p.2.2) ∈ p.1.dom}⟩, p.2.1)) '' T) (c.image _) (Set.forall_mem_image.2 fun p m => ?_)).imp
    fun f h => ⟨h.1, deg h.2.1, fun p m => by simpa only [Cox.Inj, Prod.add_def, add_zero] using! h.2.2 _ ⟨p, m, rfl⟩⟩
  have ⟨x, y⟩ := k p m
  exact ⟨⟨⟨fun _ _ _ _ d m => by simpa using! x.top (deg d) m, fun _ _ _ _ d m => by simpa using! x.bot (deg d) m, fun _ => x.full _, fun _ => x.finite _, x.unit⟩,
    fun _ _ l => x.upper ⟨l, le_rfl⟩, fun {_ v _ _} net m => by simpa using! x.exact (v := (v, 0)) (.inl ⟨rfl, net⟩) m⟩, y⟩

instance : (rees R P).Ample := ⟨fun n => (fun _ _ => n, n), fun w => (tendsto_natCast_atTop_atTop.eventually
  ((eventually_all.2 fun a => eventually_all.2 fun j => eventually_gt_atTop (w.1 a j)).and (eventually_gt_atTop w.2))).exists.imp fun k l => by
    obtain ⟨_, f, -, net⟩ := P.net _ (sub_pos.2 l.2)
    simpa only [Prod.mk_add_mk, add_zero, zero_add] using! (free_plain P (free (R := R) (v := (fun _ _ => (k : ℝ)) - w.1) fun a => .inr fun j => sub_pos.2 (l.1 a j))).add
      (P := ⊤) ((Cox.free_net (C := rees R P) (v := (0, k - w.2)) (q := fun c => ⟨_, (net.power c).1.1⟩) (.inr ⟨rfl, sub_pos.2 l.2, net⟩)).mono (by simp))⟩

variable (S R g F n r) in
def Exact {l} (q : Fin l → functions σ V) (v : V → Width) (u : ℝ) : Prop := ∀ w, ∀ t > (0 : ℝ), w - t • price n ∈ (mod S R g F).dom →
  (∀ c, ∀ x ∈ coxTopSubspace R w ⊓ power R r t, R.pi.times (q c).1 x ∈ null R (edges F) (cells g F) → x ∈ null R (edges F) (cells g F)) ∧ ∀ k < (l : ℤ),
    cubeCohomologyDim (fun c => R.pi.times (q c).1) (fun s => coxTopSubspace R (w + #s • v) ⊓ power R r (t + #s * u)) (fun _ => null R (edges F) (cells g F)) k = 0

include P in
variable (R g) in
theorem exists_exact (h : IsLam S) {F' : Forest 𝔾 V E'} (k : Parts S F a b) (k' : Parts S F' a b) {e : ι → V} (sub : {a, b} ⊆ Set.range e) {u} (o : 0 < u) {x y : Width}
    (px : x.Pos) (py : y.Pos) {v} (eq : v = Pi.single a x + Pi.single b y + u • price n) (l) : ∃ q : Fin l → functions σ V,
      (∀ c, q c ∈ within σ e ∧ HasWidth v (q c).1 ∧ Raises R r u (q c)) ∧ Exact S R g F n r q v u ∧ Exact S R g F' n r q v u := by
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := Set.pair_subset_iff.1 sub
  obtain ⟨_, f, fn, net⟩ := P.net u o
  have free := (free_plain P ((free_single (R := R) (e := e) a px).add (free_single b py))).add (P := (within σ e).toSubmonoid) <|
    (Cox.free_net (C := rees R P) (v := (0, u)) (q := fun c => ⟨_, (net.power c).1.1⟩) (.inr ⟨rfl, o, net⟩)).mono <|
      (Submodule.span_le (p := (within σ e).toSubmodule)).2 <| Set.range_subset_iff.2 fun c => letI π := Minors.Stars.restrict ![a, b]
        ⟨⟨_, (fn c).comp π.continuous π.measurable π.isFn⟩, by simp only [show ![e a, e b] = e ∘ ![a, b] by ext i; fin_cases i <;> rfl]; rfl⟩
  have good : ∀ N ∈ ({graded S R g F n r, graded S R g F' n r} : Set _), (rees R P).Good N := by rintro _ (rfl | rfl); exacts [good_graded P h k, good_graded P h k']
  obtain ⟨q, deg, reg⟩ := Cox.exists_regular (fun _ : Fin l => free) (by simp) good univ
  simp only [Prod.mk_add_mk, add_zero, zero_add] at deg reg
  have this {E : Type} [Fintype E] (F : Forest 𝔾 V E) (reg : (rees R P).Regular (graded S R g F n r) (fun _ => (Pi.single (e a) x + Pi.single (e b) y, u)) q univ)
      (good : (rees R P).Good (graded S R g F n r)) : Exact S R g F n r q v u := fun w t p dom => by
    refine ⟨fun c x m => ?_, fun k lt => .trans ?_ (reg.cubeCohomDim_eq_zero_of_lt_card good (deg · |>.2) (w := (_, t)) ⟨dom, p⟩ (k := k) (by simpa))⟩
    · have := reg ∅ (empty_subset _) c (mem_univ c) (by simp)
      rw [good.1.cuts_empty] at this
      exact this.inj (w := (_, t)) ⟨dom, p⟩ x (by rw [graded_eq p.le, sub_add_cancel]; exact m)
    · refine congrArg (cubeCohomologyDim _ · _ k) (funext fun s => ?_)
      rw [sum_const, Prod.smul_mk, Prod.mk_add_mk, graded_eq (by dsimp; positivity), eq, nsmul_eq_mul _ u]
      exact congrArg (coxTopSubspace R · ⊓ _) (by module)
  exact ⟨q, fun c => ⟨(deg c).1, eq ▸ (deg c).2.2⟩, this F (reg _ (by simp)) (good _ (by simp)), this F' (reg _ (by simp)) (good _ (by simp))⟩

end

end SteinbergForms.Scalar.Equations
