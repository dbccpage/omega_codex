import Gln.GaussianModel.SteinbergForms.Local.TubeComparison
import Gln.GaussianModel.SteinbergForms.Local.ThetaSections.Defs
import Gln.GaussianModel.SteinbergForms.Local.Residue.Main
import Gln.GaussianModel.SteinbergForms.Local.MatrixTests.TestProperties

noncomputable section
namespace SteinbergForms.Local
open GaussianFoundations Maass RankTwoForms SteinbergRankThree SteinbergRankThree.Half Filter Topology Set Theta
open SteinbergRankThree.Datum (ℓ)
variable [SteinbergRankThree.Datum] {σ : Scale} {n : ℕ} {H Δ A J S S' α ι : Type} [Group H] [TopologicalSpace H] [Group Δ] {toH : Δ →* H} {mat : Δ →* GL (Fin n) ℚ_[ℓ]}
  {C C' D D' ε η : ℝ}

theorem Reads.weaken {ι : Type} [Fintype ι] {κ ρ : σ → Type} [∀ i, Fintype (κ i)] {U : ℝ → Set (Pt ι)} {ν b} {a : ∀ i, Matrix (ρ i) (κ i) Cl}
    (h : Reads U C D ν b a) (an : Antitone U) (l : C ≤ C') (o : D' ≤ D) : Reads U C' D' ν b a := by
  have M {s t : ℝ} (i : σ) (l : s ≤ t) : small t i ≤ small s i := p_rpow_le.2 (by gcongr)
  refine ⟨h.int, h.zero, fun p => (h.splits p).imp fun k H θ q s m => ?_, fun p k θ q s m t e => ?_⟩
  · filter_upwards [H θ (q.trans o) s ⟨l.trans m.1, m.2.trans o⟩] with i H v a b
    obtain ⟨g, m, a, b⟩ := H v a b
    exact ⟨g, m, fun x m => (a x (an l m)).trans (M i (by gcongr)), fun x m => (b x m).trans (M i (by gcongr))⟩
  · filter_upwards [h.le p k θ (q.trans o) s ⟨m.1, m.2.trans o⟩ t ⟨e.1, e.2.trans o⟩] with i H v c ⟨g, m, a, b⟩
    exact H v c ⟨g, m, fun x m => (a x m).trans (M i (by gcongr)), fun x m => (b x m).trans (M i (by gcongr))⟩

variable (n) in
abbrev Tubes := ℝ → Set (Pt (Fin n))

namespace Sections
variable (𝒮 : Sections σ A toH mat) {g : H} {w : ℝ} {p : J → A × ℝ} {U : Tubes n}

variable (J S) in
structure Reader (g : H) (w : ℝ) where
  level : ℕ
  rows : J → σ → ℕ
  mat : S → ∀ j i, Matrix (Fin (rows j i)) (Fin (𝒮.dim g w level i)) Cl

namespace Reader
variable {𝒮} (M : 𝒮.Reader J S g w)

structure Good (y : S) (p : J → A × ℝ) (U : Tubes n) (C D : ℝ) : Prop where
  reads (j : J) : Reads (columns 𝒮.R U) C D (p j).2 (𝒮.fn g w M.level (p j).1) (M.mat y j)
  anti : Antitone U
  bdd : ∃ r < 1, ∀ x ∈ U C, ‖x‖ ≤ r
  periodic : ∀ s ≤ D, Periodic M.level (U s)

def Slow (Y : Set S) (u : α → S → Cl) (D : ℝ) : Prop := ∀ j, (∃ c : ℝ, ∀ᶠ i in σ.𝒰, M.rows j i ≤ c * 𝒮.dim g w M.level i) ∧
  ∃ (t : Finset α) (a : PolyMat σ t (fun i => Fin (M.rows j i)) fun i => Fin (𝒮.dim g w M.level i)),
    a.IsInt ∧ a.SlowOn ((fun y v => u v.1 y) '' Y) D ∧ ∀ y, M.mat y j = a.eval (u ·.1 y)

abbrev comap {I : Type} (e : I → J) : 𝒮.Reader I S g w := ⟨M.level, fun j => M.rows (e j), fun y j => M.mat y (e j)⟩

variable {M}

theorem Good.comap {I y} (h : M.Good y p U C D) (e : I → J) : (M.comap e).Good y (fun j => p (e j)) U C D := ⟨fun j => h.reads (e j), h.anti, h.bdd, h.periodic⟩

theorem Good.mono {y} (h : M.Good y p U C D) (l : C ≤ C') (o : D' ≤ D) : M.Good y p U C' D' :=
  ⟨fun j => (h.reads j).weaken (antitone_columns h.anti _) l o, h.anti, h.bdd.imp fun _ => .imp_right fun k x m => k x (h.anti l m), fun s k => h.periodic s (k.trans o)⟩

end Reader

def Readable (U : Tubes n) (C : ℝ) : Prop := ∀ g w D, ∃ (S : Type) (M : 𝒮.Reader (A × ℝ) S g w) (y : S), M.Good y id U C D

def ReadableOn (Y : Set S) (u : α → S → Cl) (U : S → Tubes n) (C : ℝ) : Prop :=
  ∀ g w D, ∃ M : 𝒮.Reader (A × ℝ) S g w, M.Slow Y u D ∧ ∀ y ∈ Y, M.Good y id (U y) C D

variable {Y : Set S} {u : α → S → Cl} {W : S → Tubes n}

variable {𝒮} in
theorem Readable.mono (h : 𝒮.Readable U C) (l : C ≤ C') : 𝒮.Readable U C' := fun g w D => let ⟨S, M, y, k⟩ := h g w D; ⟨S, M, y, k.mono l le_rfl⟩

variable {𝒮} in
theorem Readable.anti (h : 𝒮.Readable U C) : Antitone U := let ⟨_, _, _, k⟩ := h 1 0 0; k.anti

variable {𝒮} in
theorem ReadableOn.mono (h : 𝒮.ReadableOn Y u W C) (l : C ≤ C') : 𝒮.ReadableOn Y u W C' :=
  fun g w D => (h g w D).imp fun _ => .imp_right fun k y m => (k y m).mono l le_rfl

variable {𝒮} in
theorem ReadableOn.readable (h : 𝒮.ReadableOn Y u W C) {y} (m : y ∈ Y) : 𝒮.Readable (W y) C := fun g w D => let ⟨M, _, k⟩ := h g w D; ⟨S, M, y, k y m⟩

theorem readableOn (h : IsCut Y u W C) (s : Saturated Y u) (t : Steady Y (C + C) W) (p : 1 ≤ C) : 𝒮.ReadableOn Y u W (2 * C + 1 + 1) := fun g w D => by
  have an (y m) := antitone_columns (t.anti y m) 𝒮.R
  obtain ⟨k, H, P⟩ := ((((h.columns s p 𝒮.R).presented (by positivity) an).exists_reads σ s (by positivity) an D).and (t.periodic D)).exists
  choose v R a B I L E using fun j : A × ℝ => (H (𝒮.isSystem g w k j.1) j.2).exists
  exact ⟨⟨k, R, fun y j => (a j).eval (u ·.1 y)⟩, fun j => ⟨by simpa using B j, v j, a j, I j, L j, fun _ => rfl⟩,
    fun y m => ⟨fun j => (E j).reads m, t.anti y m, (t.mono (by linarith)).bdd y m, P y m⟩⟩

theorem exists_far (g w) (b : GL (Fin n) ℚ_[ℓ]) (o) {r} (p : 0 < r) : ∃ M : 𝒮.Reader (A × ℝ) Unit g w, ∀ D, M.Good () id (farTube b.1 o r) (max 2 r) D := by
  obtain ⟨k, l⟩ := (eventually_all.2 fun i => eventually_all.2 fun j => eventually_level (b⁻¹.1 i j)).exists
  choose R a H using fun j : A × ℝ => 𝒮.far g w k j.1 b o j.2 p l
  have t := steady_far (Y := (univ : Set Unit)) (C := max 2 r) b o p (by simp) (by simp)
  refine ⟨⟨k, R, fun _ => a⟩, fun D => ⟨fun j => H j _ (by simp) D, t.anti () trivial, t.bdd () trivial, fun s _ x m y e => ?_⟩⟩
  simpa only [farTube, axial, image_act, mem_preimage, mem_ofPred, act_apply, Leaf.Roots.sum_apply, Leaf.Roots.smul_apply, mul_one, apply_eq_of_coordAt e (l ..)] using m

theorem readable_far (b : GL (Fin n) ℚ_[ℓ]) (o) {r} (p : 0 < r) : 𝒮.Readable (farTube b.1 o r) (max 2 r) :=
  fun g w D => let ⟨M, h⟩ := 𝒮.exists_far g w b o p; ⟨_, M, (), h D⟩

variable (toH mat) in
def Covers (V : Set H) (C D : ℝ) (g : H) (U : Tubes n) (g' : H) (U' : Tubes n) : Prop := ∃ δ, (∃ u ∈ V, g' = toH δ * g * u) ∧ Shift C D U' (act (mat δ).1 '' U ·)

theorem _root_.SteinbergForms.Local.Shift.covers {V U'} (h : Shift C D U' U) (m : V ∈ 𝓝 1) : Covers toH mat V C D g U g U' := ⟨1, ⟨1, mem_of_mem_nhds m, by simp⟩, by simpa using h⟩

variable {k K : Lin} [Tensor k] [Tensor K] [ValuedField K] [AdicField σ K] (T : Test k ι A)

variable (S) in
abbrev Model (g : ι → H) := ∀ b, 𝒮.Reader (A × ℝ) S (g (T.label b)) (T.degree b)

namespace Model
variable {𝒮 T} {g : ι → H} (M : 𝒮.Model S T g) (y : S) {U : ι → Tubes n}

abbrev mats (η : ℝ) (j : Fin T.m) := tensor (fun b (j : Fin T.m) => (M b).mat y (T.site j, T.order j - η)) (T.factor j, j)

def test (η : ℝ) (Y : Fin T.m → K.Sub Unit) (θ : ℝ) : ℝ := Local.test (M.mats y η) Y θ

def Good (U : ι → Tubes n) (C D : ℝ) : Prop := ∀ b, (M b).Good y id (U (T.label b)) C D

omit [Tensor k] in
variable {M y} in
theorem Good.mono (h : M.Good y U C D) (l : C ≤ C') (o : D' ≤ D) : M.Good y U C' D' := fun b => (h b).mono l o

end Model

omit [Tensor k] in
theorem exists_model {U : ι → Tubes n} (h : ∀ l, 𝒮.Readable (U l) C) (g D) : ∃ M : 𝒮.Model Unit T g, M.Good () U C D := by
  choose S M y k using fun b => h (T.label b) (g (T.label b)) (T.degree b) D
  exact ⟨fun b => ⟨(M b).level, (M b).rows, fun _ => (M b).mat (y b)⟩, fun b => ⟨(k b).1, (k b).2, (k b).3, (k b).4⟩⟩

omit [Tensor k] in
variable (K) in
theorem compare (p : 0 < ε) : ∃ V ∈ 𝓝 (1 : H), ∀ C, ∀ᶠ θ in atTop, ∀ {η η' D : ℝ}, -1 ≤ η → η < η' → η' ≤ 1 → 4 * θ / (η' - η) ≤ D →
    ∀ {S S' g g' U U' y y'} {M : 𝒮.Model S T g} {M' : 𝒮.Model S' T g'}, M.Good y U C D → M'.Good y' U' C D →
      (∀ l, Covers toH mat V C D (g l) (U l) (g' l) (U' l)) → ∀ Y : _ → K.Sub Unit, M'.test y' η' Y θ ≤ M.test y η Y θ + ε := by
  obtain ⟨h, q, N⟩ := 𝒮.cong (ε / 4 / (T.n + 1)) (by positivity)
  obtain ⟨B, L, B0⟩ := ((eventually_all.2 fun j => eventually_ge_atTop (T.order j + 1)).and (eventually_ge_atTop 0)).exists
  refine ⟨_, N T.site, fun C => ?_⟩
  have E : 0 ≤ 6 * B * max C 1 := by positivity
  filter_upwards [eventually_gt_atTop (6 * B * max C 1), (tendsto_const_nhds.div_atTop tendsto_id (a := 6 * B * max C 1)).eventually_le_const (show 0 < ε / 4 by positivity)]
    with θ l e η η' D a b c d S S' g g' U U' y y' M M' G G' cov Y
  have t := E.trans_lt l
  rw [div_le_iff₀' (sub_pos.2 b)] at d
  have D0 : 0 < D := by nlinarith
  have this (x : Fin T.n) : Cong θ (6 * B * max C 1) (ε / 4 / (T.n + 1)) (fun j => (M x).mat y (T.site j, T.order j - η)) fun j => (M' x).mat y' (T.site j, T.order j - η') := by
    obtain ⟨δ, ⟨u, m, e⟩, s⟩ := cov (T.label x)
    have G := (G x).mono (le_max_left C 1) le_rfl
    have G' := (G' x).mono (le_max_left C 1) le_rfl
    generalize M' x = R at G'; generalize g' (T.label x) = f at R G' e; subst e
    have w : T.degree x ≤ (1 + h) * T.degree x := le_mul_of_one_le_left (T.degree_pos x).le (by linarith)
    have c1 := le_max_left C 1; have c2 := le_max_right C 1
    refine m _ δ (T.degree_pos x) w w c2 (fun j => G.reads (T.site j, T.order j - η)) (fun j => G'.reads (T.site j, T.order j - η')) (fun r ⟨i, j⟩ => ?_) t (by nlinarith)
      fun j => .inr (by dsimp only [id]; refine ⟨?_, ?_, ?_⟩ <;> linarith [L j])
    exact ⟨G'.periodic r j, G'.bdd.imp fun _ => .imp_right fun k x m => k x (G'.anti (by linarith) m), (G'.anti (by linarith)).trans (s _ ⟨by linarith, by linarith⟩)⟩
  have := ((Cong.tensor this fun _ => by positivity).comap fun j => (T.factor j, j)).test_le Y (fun j => ((G _).reads _).int.onFactor) (fun j => ((G' _).reads _).int.onFactor) t E
  have s : ∑ _ : Fin T.n, ε / 4 / (T.n + 1) ≤ ε / 4 := by rw [Fin.sum_const, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀' (by positivity)]; linarith
  have a := test_add_le (M.mats y η) Y t E
  change M'.test y' η' Y θ ≤ Local.test (M.mats y η) Y _ + _ + _ at this
  rw [Model.test.eq_1 M]; rw [id] at e; linarith

end Sections
end SteinbergForms.Local
