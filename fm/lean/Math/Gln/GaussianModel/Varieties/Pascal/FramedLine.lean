import Gln.GaussianModel.Varieties.Pascal.Defect
import Gln.GaussianModel.RankTwo.SecondReduction.PascalLine.Intrinsic.FrameFlip

noncomputable section

namespace GaussianVarieties.Pascal
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Filter Polynomial Matrix RankTwoForms.Planes
open Maass (Scale AllFields)
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Reduction (Reduces)
open RankTwoForms.Integers.Pascal.Intrinsic (outside Has op_eq_act coeff_cut exchange exchange_mul exchange_outside below)
open scoped Kronecker

abbrev Mark := Option Qbar × ℝ

def tripod : Set Mark := {m | m.1 = none ∨ m.1 = some 0 ∨ m.1 = some 1}

variable {τ : Scale} {L Ω : Lin} {M M' : Width τ} {s t ε δ : ℝ} {μ : Type}

def step {R} (𝒜 : RankTwoForms.Planes.Acts M R L) (m : Mark) : L.Sub Unit := m.1.elim (𝒜.polys Unit m.2) fun b => 𝒜.kernel Unit 1 b m.2

abbrev test (N : ℕ) (o : Option Qbar) (n : ℕ) : Matrix (Fin N) (Fin N) Qbar := outside N (o.getD 0) (Has o n)

variable [World L] {W : AllFields τ L} (F : Frame W M) (G : Frame W M')

theorem Exact.exists_value [Ranked Ω] {x : Spec L Ω} (e : Exact (constants L) x) {u : L.Map Unit Unit} (n : Neutral u.graph) :
    ∃ u' : Ω.Map Unit Unit, x u.graph = u'.graph ∧ rk u'.ker = rk u.ker := by
  obtain ⟨u', h⟩ : ∃ u' : Ω.Map Unit Unit, u'.graph = x u.graph :=
    ⟨_, Lin.Map.graph_ofGraph _ (by simp [← e .fst n]) (by simp [← e.comap .inr n])⟩
  exact ⟨u', h.symm, by simp [Lin.Map.ker, Lin.Map.preimage, Lin.Sub.relPreimage_bot, h, ← e.comap .inl n]⟩

theorem reduces_of_graph [Ranked Ω] {x : Spec L Ω} {u : L.Map Unit Unit} {u' : Ω.Map Unit Unit} (h : x u.graph = u'.graph) : Reduces x u u' :=
  ⟨u.graph, by simp, by simp [h]⟩

theorem Alike.of_mapsTo [Tensor Ω] {A B : μ → Ω.Sub Unit} (u : Ω.Map Unit Unit) (k : rk u.ker ≤ δ) (h : ∀ m, exc (A m) (u.preimage (B m)) ≤ ε)
    (r : ∀ m, rk (B m) ≤ rk (A m) + t) : Alike (2 * ε + t + δ + δ) A B := .of_map u k fun m => by
  rw [dist_eq_two_mul_excess, u.rk_preimage]
  linarith [h m, r m, excess_eq_rank_sub_rank_inf₂ u.range (B m), rk_mono (inf_le_right : u.range ⊓ B m ≤ _), u.rk_ker_add_range]

structure Joint where
  act : (∀ i, Matrix (Fin (M i) × Fin (M' i)) (Fin (M i) × Fin (M' i)) Qbar) → L.Map Unit Unit
  kronecker {a b} : Entries Adm a → Entries Adm b → (act fun i => a i ⊗ₖ b i) = F.act a * G.act b
  mul {a b} : Entries Adm a → Entries Adm b → (Entries Adm fun i => a i * b i) ∧ (act fun i => a i * b i) = act a * act b
  congr {a b} : Entries Adm a → (∀ᶠ i in τ.𝒰, a i = b i) → act a = act b
  perm (σ : ∀ i, Function.End (Fin (M i) × Fin (M' i))) : (Neutral ⊓ On (F.sites ∪ G.sites)).HasMap (act fun i => submatrix 1 (σ i) id)

theorem nonempty_joint (d : Disjoint F.sites G.sites) : Nonempty (Joint F G) := by
  obtain ⟨H, sites, prod⟩ := F.exists_kronecker G d
  refine ⟨fun a => H.act fun i => (a i).submatrix (M.split M' i) (M.split M' i), prod _ _, fun a b => ⟨a.mul b (by simpa using M.poly.mul M'.poly), ?_⟩,
    fun a e => H.act_congr (a.submatrix _ _) (e.mono fun _ e => by rw [e]), fun σ => ⟨?_, sites ▸ H.on_act ((Entries.one.submatrix _ _).submatrix _ _)⟩⟩
  · simp only [← H.act_mul (a.submatrix _ _) (b.submatrix _ _), submatrix_mul_equiv]
  · exact Lin.Map.mor_zero_iff.1 (H.mor_act (D := 0) (.submatrix (.submatrix .one _ _) _ _))

variable [M.Linear] [M'.Linear]

theorem step_eq_ker (o : Option Qbar) {n} (r : M.Ratio n t) :
    Entries Adm (fun i => test (M i) o (n i)) ∧ step F.toActs (o, t) = (F.act fun i => test (M i) o (n i)).ker := by
  suffices ∃ T, IsOper Adm T ∧ step F.toActs (o, t) = (F.oper Unit Unit T).ker ∧ (fun i => test (M i) o (n i)) = operMatrix M M T by
    obtain ⟨T, h, e, k⟩ := this
    rw [e, k, Acts.oper, op_eq_act F (fun _ => Fin.cast (by simp)) fun i _ u => by
      simp [Space.monomials, Fin.ext_iff, Nat.mod_eq_of_lt (show u < M i by simpa using u.2)]]
    exact ⟨h.entries Width.Linear.short, rfl⟩
  cases o with
  | none =>
    refine ⟨_, IsOper.id.sub (.cut n), ?_, by ext; simp [outside, operMatrix, coeff_cut]; grind⟩
    rw [F.oper_sub .id (.cut n), ← Acts.rem, F.rem_X_pow r]
    ext x; simp [step, Acts.mem_polys, sub_eq_zero, @eq_comm _ x]
  | some b =>
    refine ⟨_, .jet (.adm b) n, ?_, by ext; simp [outside, operMatrix, coeff_cut]; grind⟩
    rw [step, Option.elim, Acts.kernel, F.polys_eq_top (by simp), top_inf_eq, Acts.jet,
      F.oper_cut_congr (T := fun _ p => p) (S := fun _ p => taylor b p) .id (.taylor (.adm _)) (M.ratio_len (M.ratio_nonneg r)) r]

theorem step_mono (l : s ≤ t) : step F.toActs (none, s) ≤ step F.toActs (none, t) := F.polys_mono l

theorem step_anti (b : Qbar) (l : s ≤ t) : step F.toActs (b, t) ≤ step F.toActs (b, s) := inf_le_inf_left _ fun x m => by
  rw [Lin.Map.mem_preimage, Lin.Sub.mem_bot] at m ⊢
  rw [← F.cut_jet (.adm _) l, m, map_zero]

def clamp (t : ℝ) : ℝ := max 0 (min t 1)

theorem clamp_mem (t) : clamp t ∈ Set.Icc 0 1 := by simp [clamp]

theorem rk_step (m) : rk (step F.toActs m) = m.1.elim (clamp m.2) fun _ => 1 - clamp m.2 := by
  have key {f : ℝ → ℝ} (mono : Monotone f) (b : ∀ t, 0 ≤ f t ∧ f t ≤ 1) (h : ∀ t, 0 ≤ t → t ≤ 1 → f t = t) t : f t = clamp t := by
    have := @mono t 0; have := @mono 1 t; have := h 0; have := h 1; have := b t; have := h t; clear b h; grind [clamp]
  obtain ⟨_ | b, t⟩ := m
  · exact key (fun _ _ l => rk_mono (step_mono F l)) (fun _ => ⟨by simp, rk_le_one _⟩) (fun _ z l => F.rk_polys z (by simpa)) t
  have := key (f := fun t => 1 - rk (step F.toActs (b, t))) (fun _ _ l => sub_le_sub_left (rk_mono (step_anti F b l)) _) (by simp [rk_le_one])
    (fun t z l => (congrArg (1 - ·) (F.rk_kernel (.adm _) z l (by simp))).trans (by simp)) t
  simp [← this]

theorem dist_step_eq (o) : dist (step F.toActs (o, s)) (step F.toActs (o, t)) = |clamp s - clamp t| := by
  wlog l : s ≤ t generalizing s t
  · rw [dist_comm, abs_sub_comm, this (le_of_not_ge l)]
  rw [abs_of_nonpos (by grind [clamp])]
  cases o
  · simp [dist_of_le (step_mono F l), rk_step]
  · simp [dist_comm (step _ (_, s)), dist_of_le (step_anti F _ l), rk_step]

theorem dist_step (o) : dist (step F.toActs (o, s)) (step F.toActs (o, t)) ≤ |s - t| := by rw [dist_step_eq]; grind [clamp]

theorem step_clamp_eq_step (o t) : step F.toActs (o, clamp t) = step F.toActs (o, t) := by rw [← dist_eq_zero, dist_step_eq]; grind [clamp]

theorem step_eq_test (m) : step F.toActs m = (F.act fun i => test (M i) m.1 (M.len (clamp m.2) i)).ker :=
  (step_clamp_eq_step F ..).symm.trans (step_eq_ker F _ (M.ratio_len (clamp_mem _).1)).2

theorem on_step (m) : On F.sites (step F.toActs m) :=
  step_eq_test F m ▸ (F.on_act (step_eq_ker F _ (M.ratio_len (clamp_mem _).1)).1).preimage (Class.bot _)

theorem step_move (g m) : step (F.move g).toActs m = perm g (step F.toActs m) := by simp [step_eq_test, Hom.map_preimage]; rfl

theorem exists_along_frame (e : Site ↪ Site) : ∃ G : Frame W M, G.sites ⊆ .range e ∧ ∀ m, step G.toActs m = along e (step F.toActs m) := by
  obtain ⟨g, h⟩ := (agrees e F.finite.countable).exists
  exact ⟨F.move g, by simp [Set.image_congr h], fun m => by rw [step_move, along_eq (on_step F m) h]⟩

theorem act_below {n x} (q : M.Ratio n t) (y : x ∈ step F.toActs (none, t)) :
    (Entries Adm fun i => below (M i) (n i)) ∧ F.act (fun i => below (M i) (n i)) x = x := by
  obtain ⟨a, e⟩ := step_eq_ker F none q
  have k (N n) : below N n = 1 - test N none n := by ext u w : 1; simp [below, outside, diagonal_apply, one_apply, Fin.ext_iff]; grind
  rw [e, Lin.Map.mem_preimage, Lin.Sub.mem_bot] at y
  simp only [k]
  refine ⟨Entries.one.sub a, ?_⟩
  simpa only [sub_add_cancel, F.act_one, Lin.Map.add_apply, y, add_zero, Lin.Map.one_apply] using DFunLike.congr_fun (F.act_add (Entries.one.sub a) a).symm x

theorem exists_exchange (J : Joint F G) : ∃ u : L.Map Unit Unit, Neutral u.graph ∧ u.ker = ⊥ ∧
    ∀ o {k n t t' v v'}, M.Ratio k t → M'.Ratio k t' → M.Ratio n v → M'.Ratio n v' → v < 1 → v' < 1 →
      step F.toActs (o, t) ⊓ (step F.toActs (none, v) ⊓ step G.toActs (none, v')) ≤ u.preimage (step G.toActs (o, t')) := by
  have s : Entries Adm fun i => submatrix 1 (exchange (N := M i) (N' := M' i)) id := Entries.one.submatrix _ _
  have inv := (J.mul s s).2.symm.trans (.trans (by simp only [exchange_mul, one_kronecker_one]) (J.kronecker .one .one))
  rw [F.act_one, G.act_one] at inv
  refine ⟨_, (J.perm fun _ => exchange).1, (Lin.Map.injective_iff _).1 (Function.Involutive.injective (DFunLike.congr_fun inv)), ?_⟩
  intro o k n t t' v v' r r' q q' l l' x m
  obtain ⟨e, y⟩ := act_below F q m.2.1; obtain ⟨e', y'⟩ := act_below G q' m.2.2
  obtain ⟨a, h⟩ := step_eq_ker F o r; obtain ⟨a', h'⟩ := step_eq_ker G o r'
  have z := e.kronecker e' fun _ _ => Adm.mul
  have p := J.mul (Entries.one.kronecker a' fun _ _ => Adm.mul) s; have p' := J.mul s (a.kronecker .one fun _ _ => Adm.mul)
  have key := (J.mul p.1 z).2.symm.trans <| .trans (J.congr (J.mul p.1 z).1 <| by
    filter_upwards [M.le_len q l, M'.le_len q' l'] with i l l'
    exact exchange_outside (by simpa [Width.len] using l) (by simpa [Width.len] using l') _ _) (J.mul p'.1 z).2
  rw [p.2, p'.2, J.kronecker e e', J.kronecker .one a', J.kronecker a .one, F.act_one, G.act_one] at key
  replace m := Lin.Sub.mem_bot.1 (Lin.Map.mem_preimage.1 (h.le m.1))
  simpa [y, y', m, h'] using DFunLike.congr_fun key x

theorem alike_frames [Tensor Ω] (x : Point L Ω) (exact : Exact (constants L) x.toSpec) (p : 0 < M'.scale) (e : ε ∈ Set.Ioc 0 1) (near : |M.scale / M'.scale - 1| ≤ ε) :
    Alike (12 * ε) (fun m => x (step F.toActs m)) fun m => x (step G.toActs m) := by
  wlog d : Disjoint F.sites G.sites generalizing G
  · obtain ⟨g, d⟩ := Site.exists_disjoint G.finite.countable F.finite.countable
    have := this (G.move g) (by simpa)
    simp only [step_move, x.map_perm] at this; simpa only [← along_perm, Alike.along_right] using this
  obtain ⟨u, n, inj, h⟩ := (nonempty_joint F G d).elim (exists_exchange F G)
  obtain ⟨u', value, k⟩ := exact.exists_value n
  refine (Alike.of_mapsTo (ε := 6 * ε) (t := 0) u' k.le (fun ⟨o, t⟩ => ?_) (by simp [rk_step])).mono (by simp [inj]; linarith)
  refine (excess_mono₃ le_rfl (fun y m => Lin.Map.mem_preimage.2 ((reduces_of_graph value).mapsTo (fun _ => Lin.Map.mem_preimage.1) y m))).trans ((x.excess_spec_le _ _).trans ?_)
  rw [← step_clamp_eq_step F, ← step_clamp_eq_step G]; have m := clamp_mem t; generalize clamp t = t at *
  have r {t} (z : 0 ≤ t) : M'.Ratio (M.len t) (t * (M.scale / M'.scale)) := mul_div_assoc t .. ▸
    (Tendsto.div (M.ratio_N (M.ratio_len z)) M'.ratio_scale p.ne').congr fun i => div_div_div_cancel_right₀ (mod_cast ((Width.N τ).pos i).ne') ..
  generalize M.scale / M'.scale = ρ at *
  obtain ⟨⟨e, e'⟩, ⟨lo, hi⟩, t₀, t₁⟩ := And.intro e (And.intro (abs_le.1 near) m)
  have z : 0 ≤ 1 - ε := by linarith
  have w : 0 ≤ (1 - ε) * ρ ∧ (1 - ε) * ρ < 1 ∧ 1 - 2 * ε ≤ (1 - ε) * ρ := by and_intros <;> nlinarith
  replace h := h o (M.ratio_len (mul_nonneg t₀ z)) (r (mul_nonneg t₀ z)) (M.ratio_len z) (r z) (by linarith) w.2.1
  have key {M : Width τ} [M.Linear] (F : Frame W M) {v : ℝ} (z : 0 ≤ v) (l : v ≤ 1) (X) :
      exc X (step F.toActs (none, v)) ≤ 1 - v ∧ dist (step F.toActs (o, t)) (step F.toActs (o, t * v)) ≤ 1 - v :=
    ⟨(excess_mono₃ le_top le_rfl).trans_eq (by simp [excess_of_ge₂ le_top, rk_step, clamp, z, l]), by grw [dist_step, abs_of_nonneg] <;> nlinarith⟩
  obtain ⟨a, a'⟩ := key F z (by linarith) (step F.toActs (o, t)); obtain ⟨c, c'⟩ := key G w.1 w.2.1.le (step F.toActs (o, t))
  rw [dist_comm, ← mul_assoc] at c'
  have := (excess_triangle₄ ..).trans (add_le_add ((excess_mono₃ le_rfl h).trans ((excess_inf_le₂ ..).trans
    (add_le_add ((excess_le_dist₂ ..).trans a') ((excess_inf_le₂ ..).trans (add_le_add a c))))) ((u.excess_preimage_le₄ ..).trans ((excess_le_dist₂ ..).trans c')))
  linarith [w.2.2]

end GaussianVarieties.Pascal
