import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.InteriorSplitting
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.RowComparison
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.SectionMaps

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.Interior
open CategoryTheory GaussianFoundations.Laurent QuaternionForms Filter Finset Model Model.Over
open Grand.Limit (Divisors)
open Products (GradedSubmodules Shifted)
open Products.Rough (ex dm HasLengths ex_eq dim_map_eq_sub_dim_inf_ker dim_submodule_mono convex_of convex_add convex_smul convex_nsmul)
open Transport (IsAmple)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a b c e o : Deg H} {s t : Y.Ring}

local notation "𝐡" => Tests.Space.polar H
local notation "Cvx" => Grand.Limit.IsConvex

open Grand Grand.Variety Topology Yoneda
open FormsAsCovers.Summit.Products.Lat (Stage)
open FormsAsCovers.Summit.Products.Lat.Frame.Tiny (near_add)

variable {F : Products.Lat.Frame ι X H} {W : Stage F} {S : Products.Generic.Site W} {g p : Products.Lat.Point} {δ m : ℝ} {ν D z : ι → Deg H} {J : Site ↪ Site}

theorem Sees.tendsto_miss {B : Ground} {A : B.Tame tripleUltrafilter} {R : Inner Y H A} {g u} (h : Sees M R g u) (p : Cvx a.1) (c : Cvx b.1) (m : s ∈ Y.all.sec ↑(b - a)) :
    Tendsto (fun i => (dim M (b + g i) - reach M (a + g i) (b + g i) s) / u i) atTop (𝓝 (miss R a b s)) := by
  have key {a : Deg H} {s} (p : Cvx a.1) (m : s ∈ Y.all.sec ↑(b - a)) : Tendsto (fun i => reach M (a + g i) (b + g i) s / u i) atTop (𝓝 (Mx.rk (R.act a b fun _ => s))) := by
    convert h (α := Unit) (β := Unit) (s := fun _ _ => s) (fun _ => p) (fun _ => c) fun _ _ => m using 2
    · rw [blockRank_unit, Model.reach, add_sub_add_right_eq_sub]
    exact (Mx.rk_submatrix (R.act a b fun _ => s) (Equiv.uniqueSigma fun _ : Unit => _) (Equiv.uniqueSigma fun _ : Unit => _)).symm
  simpa only [reach_one, sub_div] using! (key c (Y.all.one_mem_sub b)).sub (key p m)

theorem near_tiny (tiny : F.Tiny ν) (g) : F.Near g (F.deg g + ν) := tiny.congr (by simp)

theorem Short.tiny [NeZero d] (h : Short S g m) (soft : IsSoft S) (tiny : F.Tiny ν) (cv : ∀ n, Cvx (ν n).1 ∧ 0 ≤ ν n) (pos : 0 < m) :
    S.GenericLengthLe (fun n i => Split.row (S.N n) (F.deg g n + ν n + F.deg (S.far i) n)) (2 * m) := by
  filter_upwards [h, soft.loss_le (F.near_deg g) tiny cv pos] with n h l
  exact h.mono fun i h => by
    have := l i; rw [Split.loss] at this; linarith [Split.bar_le_left (S.N n) (F.deg g n + F.deg (S.far i) n) (F.deg g n + ν n + F.deg (S.far i) n)]

variable (M) in
def Sect.coker (σ : Sect Y H) (b : Deg H) : ℝ := ex ⊤ (mul M (b - σ.e) b σ.s).hom.range

section
variable [HasLengths M] (σ τ : Sect Y H)

theorem Sect.coker_eq (h : a + σ.e = b) : σ.coker M b = dim M b - reach M a b σ.s := by rw [coker, ex_eq, top_inf_eq, ← eq_sub_of_add_eq h]; rfl

theorem Sect.coker_mul : (σ * τ).coker M b ≤ σ.coker M b + τ.coker M (b - σ.e) := by
  obtain ⟨a, rfl⟩ : ∃ a, a + τ.e + σ.e = b := ⟨b - σ.e - τ.e, by simp⟩
  have e : a + (σ * τ).e = a + τ.e + σ.e := by rw [e_mul]; abel
  have := Sect.frobenius (M := M) σ 1 τ a
  rw [_root_.mul_one, one_mul, rank_one] at this; simp only [Sect.rank] at this; rw [e] at this
  rw [coker_eq _ e, coker_eq σ rfl, add_sub_cancel_right, coker_eq τ rfl]; linarith

theorem Sect.coker_add_nsmul_le_pow_mul {U : GradedSubmodules M} (reg : IsRegular M) (cv : Cvx e.1) (far : Cvx (b - d • e).1) (n : ℕ) :
    σ.coker (GradedSubmodules.quot U) (b + n • e) ≤ (d + 1) ^ n * σ.coker (GradedSubmodules.quot U) b := by
  obtain ⟨z, div⟩ := Products.Lat.exists_divides (Y := Y) cv
  induction n with
  | zero => rw [zero_nsmul, add_zero, pow_zero, one_mul]
  | succ n ih =>
    grw [pow_succ', mul_assoc, ← ih, succ_nsmul, ← add_assoc]
    replace far : Cvx (b + n • e - d • e).1 := convex_add far (convex_nsmul cv n)
    generalize b + n • e = b at far
    have fin := Rk_row_ne_top ((show HasLengths (GradedSubmodules.quot U) from inferInstance) b).1 ⊤ (mul (Y := Y) (GradedSubmodules.quot U) (b - σ.e) b σ.s).hom.range
    have all : ⊤ ≤ ⨆ j, Submodule.map ((GradedSubmodules.quot U).act b (b + e) (Y.all.of e (z j))).hom ⊤ := by
      refine (U.1 _).range_mkQ.ge.trans ?_
      rw [← Submodule.map_top, ← Products.Lat.Divides.spans (δ := d • e) div reg far cv rfl, Submodule.map_iSup]
      exact iSup_mono fun j => by rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩; exact ⟨Submodule.Quotient.mk w, trivial, rfl⟩
    refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun (_ : Fin (d + 1)) (_ : _ ∈ univ) => fin) <| (Rk.mono_left all).trans <| (Rk.iSup_le_sum ..).trans <|
      sum_le_sum fun j _ => (Rk.anti_right ?_).trans (Rk.map_le ..)).trans_eq (by rw [ENNReal.toReal_sum fun _ _ => fin, Fin.sum_const, nsmul_eq_mul, Nat.cast_succ]; rfl)
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩; simp only [mul, sub_sub_cancel]
    exact ⟨_, ((Shifted.central (GradedSubmodules.quot U) e (Y.all.cen e (z j))).comm (sub_add_eq_add_sub b σ.e e) rfl (Y.all.of σ.e σ.s) w).symm⟩

end

variable (S g) in
def ceiling (R : ℕ) : Products.Lat.Point := g + R • (g + S.g + S.L.up 1 + Products.Lat.Dir.slow.by 1)

variable (S g) in
def IsOnto (R : ℕ) (σ : ∀ n, Sect (W.Y n) H) (δ : ℝ) : Prop := ∀ᶠ n in F.𝒰, Cvx (σ n).e.1 ∧ ∀ᶠ i in hyperfilter ℕ, ∀ b : Deg H, Cvx (b - (σ n).e - F.deg g n).1 →
  Cvx (F.deg (ceiling S g R) n - b).1 → (σ n).coker (GradedSubmodules.quot (S.N n)) (b + F.deg (S.far i) n) ≤ δ * S.unit n i

namespace IsOnto
variable {R : ℕ} {σ τ : ∀ n, Sect (W.Y n) H} {ε : ℝ} (h : IsOnto S g R σ δ)

theorem one : IsOnto S g R 1 0 := .of_forall fun _ => ⟨(convex P).Convex.zero_mem, .of_forall fun _ _ _ _ =>
  (Sect.coker_eq 1 (add_zero _)).trans_le ((sub_eq_zero.2 (reach_one ..).symm).trans (zero_mul _).symm).le⟩

theorem of_base [NeZero d] (pos : 0 < R) (h : ∀ᶠ n in F.𝒰, ∃ v : Deg H, Cvx v.1 ∧ Cvx ((σ n).e - v).1 ∧
    ∀ᶠ i in hyperfilter ℕ, (σ n).coker (GradedSubmodules.quot (S.N n)) (F.deg g n + v + F.deg (S.far i) n) ≤ δ * S.unit n i) : IsOnto S g R σ ((d + 1) ^ (d * R) * δ) :=
  h.mono fun n ⟨v, x, y, h⟩ => ⟨convex_add x y, h.mono fun i h b lo hi => by
    have d0 := NeZero.pos d
    grw [mul_assoc, ← h, ← (σ n).coker_add_nsmul_le_pow_mul (W.isTame.regular n) (convex_smul (t := (d * R : ℝ)⁻¹) (convex_add lo y rfl) (by positivity))]
    · exact le_of_eq (congrArg _ (by match_scalars <;> field_simp <;> ring))
    refine convex_add (convex_smul (t := (R : ℝ)⁻¹) (convex_add hi x rfl) (by positivity)) (convex_add x
      (convex_smul (t := 2 ^ i - 1) (F.convex_deg (S.L.up 1 + Products.Lat.Dir.slow.by 1) n) (sub_nonneg.2 (one_le_pow₀ one_le_two))) rfl) ?_
    simp only [ceiling, Products.Generic.Site.far, F.deg_add, Summit.Near.Second.deg_nsmul, S.L.deg_up, F.deg_by]; push_cast; match_scalars <;> field_simp <;> ring⟩

include h

theorem mono (l : δ ≤ ε) : IsOnto S g R σ ε := Eventually.mono h fun n => .imp_right (·.mono fun i h b x y => (h b x y).trans (mul_le_mul_of_nonneg_right l (unit_pos n i).le))

theorem mul (k : IsOnto S g R τ ε) : IsOnto S g R (σ * τ) (δ + ε) := (Eventually.and h k).mono fun n ⟨h, k⟩ => ⟨h.1.add k.1, (h.2.and k.2).mono fun i ⟨p, q⟩ b x y => by
  rw [Pi.mul_apply, Sect.e_mul] at x
  grw [Pi.mul_apply, Sect.coker_mul, p b (convex_add x k.1) y, add_sub_right_comm, q _ (convex_of x) (convex_add y h.1), add_mul]⟩

theorem pow : ∀ l : ℕ, IsOnto S g R (σ ^ l) (l * δ)
  | 0 => by simpa using one
  | l + 1 => by simpa [pow_succ, add_mul] using (pow l).mul h

theorem miss : ∀ᶠ n in F.𝒰, ∀ (V : View S n) {b : Deg H}, Cvx (b - (σ n).e - F.deg g n).1 → Cvx (F.deg (ceiling S g R) n - b).1 → miss V.V.inner (b - (σ n).e) b (σ n).s ≤ δ * V.w :=
  Eventually.mono h fun n h V b x y => by
    have cv : Cvx (b - (σ n).e).1 := convex_add x (F.convex_deg g n)
    refine le_of_tendsto ((V.sees.tendsto_miss cv (convex_add cv h.1) ((σ n).mem_of (sub_add_cancel b _).le)).mono_left Nat.hyperfilter_le_atTop) (h.2.mono fun i h => ?_)
    rw [← Sect.coker_eq _ (by abel), div_div_eq_mul_div, div_le_iff₀ (unit_pos n i), mul_right_comm]; exact mul_le_mul_of_nonneg_right (h b x y) V.pos.le

end IsOnto

theorem exists_onto [NeZero d] {e : ι → Deg H} {N R : ℕ} {g : Bool → _} (short : ∀ k, Short S (g k) m) (N0 : 0 < N) (R0 : 0 < R)
    (h : ∀ n, Ends.IsPencil (W.Y n) (e n) ∧ ∀ k, Cvx (F.deg (g k) n - (N + 1) • e n).1) :
    ∃ x : ∀ n, Sect (W.Y n) H, (∀ n, (x n).e = e n ∧ (x n).s ∈ Subring.center _) ∧ ∀ k, IsOnto S (g k) R x ((d + 1) ^ (d * R) * (2 * m / N)) := by
  choose x mem le using fun n => exists_members (M := GradedSubmodules.quot (S.N n)) ((isFed (W.isTame.regular n)).quot _) (h n).1
  have each n : ∃ j, (∀ k, ∀ᶠ i in atTop, Split.row (S.N n) (F.deg (g k) n + F.deg (S.far i) n) ≤ m * S.unit n i) →
      ∀ᶠ i in hyperfilter ℕ, ∑ k, Sect.coker (GradedSubmodules.quot (S.N n)) ⟨_, _, mem n j⟩ (F.deg (g k) n + F.deg (S.far i) n) ≤ 2 * m / N * S.unit n i := by
    refine (em _).elim (fun short => ?_) fun no => ⟨0, (no · |>.elim)⟩
    refine ((Ultrafilter.eventually_exists_mem_iff (range N).finite_toSet).1 (Nat.hyperfilter_le_atTop ((eventually_all.2 short).mono fun i short =>
      exists_le_of_sum_le (nonempty_range_iff.2 N0.ne') ?_))).imp fun _ h _ => h.2
    refine sum_comm.trans_le ((sum_le_card_nsmul _ _ (m * S.unit n i) fun k _ => ?_).trans_eq (by simp; field_simp))
    have := le n N (F.deg (g k) n + F.deg (S.far i) n - e n) (convex_add ((h n).2 k) (F.convex_deg (S.far i) n)); rw [sub_add_cancel] at this
    exact (sum_congr rfl fun _ _ => Sect.coker_eq _ (sub_add_cancel ..)).trans_le (this.trans ((Split.dim_top_quot_eq_row ..).trans_le (short k)))
  choose j good using each
  exact ⟨fun n => ⟨_, _, mem n (j n)⟩, fun n => ⟨rfl, (x n _).2⟩, fun k => .of_base R0 ((eventually_all.2 short).mono fun n s =>
    ⟨0, (convex P).Convex.zero_mem, convex_of (h n).1.1, (good n s).mono fun _ l => le_trans (by
      rw [add_zero]; exact single_le_sum (f := fun k => Sect.coker _ _ (F.deg (g k) n + _)) (fun _ _ => ENNReal.toReal_nonneg) (mem_univ k)) l⟩)⟩

variable (W p D z J) in
structure Cutter where
  (τ y s : ∀ n, Sect (W.Y n) H)
  deg : HasDeg F τ p
  broad (n : ι) : (W.Y n).IsBroad ↑((τ n).e - D n) (τ n).s
  lies (n : ι) (k : ℕ) : Lies (.range J) ((τ n).s k)
  central (n : ι) : (y n).s ∈ Subring.center (W.Y n).Ring
  pos (n : ι) : 0 ≤ z n
  eq (n : ι) : τ n * y n = ⟨z n, 1, (W.Y n).all.one (pos n)⟩ * s n
  part (n : ι) : Cvx (s n).e.1 ∧ Cvx ((τ n).e - (s n).e).1

theorem Cutter.commute {q D' z' J'} (x : Cutter W p D z J) (y : Cutter W q D' z' J') (apart : Set.range J' ⊆ (Set.range J)ᶜ) : Commute x.τ y.τ :=
  funext fun n => Sect.ext (add_comm ..) (funext fun k => Apart.commute ⟨_, x.lies n k, (y.lies n k).mono apart⟩)

theorem Sect.s_pow (σ : Sect Y H) (l : ℕ) : (σ ^ l).s = σ.s ^ l := map_pow (⟨⟨Sect.s, rfl⟩, fun _ _ => rfl⟩ : Sect Y H →* _) ..

theorem exists_constantOfNorm [NeZero d] {L : Type} [Fintype L] (J) {Q u : ι → Deg H} {e : L → ι → Deg H} {N R : ℕ} {g : Bool → _} (soft : IsSoft S) (sum : ∀ n, F.deg p n = Q n + ∑ j, e j n)
    (lines : ∀ j n, Ends.IsPencil (W.Y n) (e j n)) (tiny : F.Tiny ν) (cv : ∀ n, Cvx (ν n).1) (m0 : 0 < m) (N0 : 0 < N) (R0 : 0 < R) (short : ∀ k, Short S (g k) m)
    (room : ∀ k, (N + 1) • p ≤ g k)
    (h : ∀ n, X.Effective ((ν n).1 - (D n - (Q n + u n)).1⁺) ∧ Split.IsLinear (u n) ∧ Cvx (Q n).1 ∧ 0 ≤ D n ∧ 0 ≤ z n ∧ Q n + u n ≤ z n) :
    ∃ C : Cutter W p D z J, (∀ n, (C.τ n).e = F.deg p n + ν n) ∧ ∀ k, IsOnto S (g k) R C.s ((Fintype.card L + 1) * ((d + 1) ^ (d * R) * (2 * m / N))) := by
  classical
  choose τ deg lies broad rest using fun n => exists_sect (Y := W.Y n) J (h n).1 (h n).2.1 (h n).2.2.1 (cv n) (h n).2.2.2.1
  choose y s step unit central eq using fun n => rest n _ (h n).2.2.2.2.1 (h n).2.2.2.2.2 1
  simp only [one_smul, pow_one] at step eq
  have all (T : Finset L) n : Cvx (∑ j ∈ T, e j n).1 := ((W.Y n).all.rich H).nef.sum_mem fun j _ => (lines j n).1
  choose o low using fun k => exists_add_of_le (room k)
  have each (T : Finset L) : ∃ x : ∀ n, Sect (W.Y n) H, (∀ n, (x n).e = ∑ j ∈ T, e j n ∧ (x n).s ∈ Subring.center _) ∧
      ∀ k, IsOnto S (g k) R x (#T * ((d + 1) ^ (d * R) * (2 * m / N))) := by
    induction T using Finset.cons_induction with
    | empty => exact ⟨1, fun _ => ⟨rfl, one_mem _⟩, fun _ => by simpa using IsOnto.one⟩
    | cons j T _ ih =>
      obtain ⟨⟨x, a, b⟩, y, c, k⟩ := And.intro ih <| exists_onto short N0 R0 fun n => ⟨lines j n, fun k => convex_add (F.convex_deg (o k) n)
        (convex_nsmul (convex_add (h n).2.2.1 (all (univ.erase j) n) rfl) (N + 1)) (by rw [low, F.deg_add, Summit.Near.Second.deg_nsmul, sum, sum_erase_eq_sub (mem_univ j)]; module)⟩
      exact ⟨y * x, fun n => ⟨by rw [sum_cons, ← (a n).1, ← (c n).1]; rfl, Subring.mul_mem _ (c n).2 (a n).2⟩, fun i =>
        ((k i).mul (b i)).mono (by rw [card_cons]; push_cast; linarith)⟩
  obtain ⟨ξ, x, onto⟩ := each univ
  have comm n σ : Commute σ (ξ n) := Sect.ext (add_comm ..) (Subring.mem_center_iff.1 (x n).2 _)
  have cξ n : Cvx (ξ n).e.1 := (x n).1 ▸ all ..
  have total n : (τ n * ξ n).e = F.deg p n + ν n := by rw [Sect.e_mul, deg, sum, add_right_comm, (x n).1]
  refine ⟨⟨τ * ξ, y, s * ξ, ⟨tiny.congr fun n => by simp only [Pi.sub_apply, Pi.mul_apply, total, add_sub_cancel_left], fun n => total n ▸ (F.convex_deg p n).add (cv n)⟩,
    fun n => ((broad n).mul (.of_mem (cξ n) (ξ n).mem)).mono (le_of_eq (by simp only [Pi.mul_apply, Sect.e_mul]; push_cast; abel)),
    fun n i => (lying _ _).mul_mem (lies n i) (Lies.of_fixed fun γ => ?_), central, fun n => (h n).2.2.2.2.1, fun n => by rw [Pi.mul_apply, ← (comm n (y n)).right_comm, eq, mul_assoc]; rfl,
    fun n => ⟨(step n ▸ cv n : Cvx (s n).e.1).add (cξ n), convex_of (h n).2.2.1 (by simp [deg, step])⟩⟩, total, fun k =>
    ((IsOnto.of_base (δ := 2 * m / N) R0 ?_).mul (onto k)).mono (by rw [card_univ]; linarith)⟩
  · obtain ⟨θ, -, _, -, inv, q⟩ := (W.Y n).hasSwaps γ (ξ n).s
    rw [Subring.mem_center_iff.1 (x n).2 θ, mul_assoc, inv, _root_.mul_one] at q; exact (congrFun q i).symm
  generalize g k = g
  refine (soft (F.near_deg g) tiny (2 * m / N) (by positivity)).mono fun n l => ⟨ν n, cv n, by rw [step, sub_self]; exact (convex P).Convex.zero_mem, .of_forall fun i => ?_⟩
  have fin a := ((show HasLengths (GradedSubmodules.quot (S.N n)) from inferInstance) a).1
  specialize l (cv n) _ (step n ▸ (s n).mem) (unit n) i; rw [loss_eq (fin _) (fin _)] at l
  rw [Sect.coker_eq (a := F.deg g n + F.deg (S.far i) n) _ (by rw [step]; abel)]
  linarith [reach_le_left (b := F.deg g n + ν n + F.deg (S.far i) n) (s := (s n).s) (fin (F.deg g n + F.deg (S.far i) n))]

end FormsAsCovers.Summit.Prime.Interior
