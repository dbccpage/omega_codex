import Gln.GaussianModel.RankTwo.Lift.BoundedHeight.Parameters.Defs
import Gln.GaussianModel.RankTwo.Lift.BoundedHeight.SystemCopies
import Gln.GaussianModel.RankTwo.Heights.Frames.SmallFrames
import Gln.GaussianModel.RankTwo.Heights.Basic

noncomputable section
namespace RankTwoForms.Lift
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Heights Set

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} (𝓛 : Legs S j)

def Sharp (u : MainLog) (ξ μ : ℝ) (X : Sys (Fun E)) : Prop :=
  ∃ m ∈ Ioc 0 μ, (∀ Λ ≥ 0, X.hull (surface S j).const Λ ≤ m + ξ * Λ) ∧ ∃ Y, 𝓛.Reduces u X Y ∧ Y.BalancedAt 𝓛.Q.w 1 ξ m

variable {𝓛} {ξ μ κ h : ℝ} {u : MainLog} {X : Sys (Fun E)} {F : Form 𝓛}

theorem Sharp.mul_const {Γ} (h : Sharp 𝓛 u ξ μ X) (x : (surface S j).const X.source) (p : 0 < rk Γ) : Sharp 𝓛 u ξ μ (X * sys (Fun.const E Γ) ⊥) := by
  obtain ⟨m, ⟨_, l⟩, h, Y, y, b⟩ := h
  have r := (Huge.Values.bot (ℋ := 𝓛.toHuge) (u := u)).reduces Γ
  refine ⟨m, ⟨‹_›, l⟩, fun Λ l => ?_, _, y.mul r, r.isLattice.balancedAt b⟩
  rw [Sys.hull_mul_const (surface S j).rich x (Sys.over_const (const_mem ..) fun e => p.ne' (by simpa using congrArg rk e)) l]
  exact h Λ l

theorem Budget.exists_relations (b : Budget 𝓛) (f : F.Valid) (size : ∀ i, 𝓛.HasSize i h F.sys) (some : ∃ u, Sharp 𝓛 u ξ (b.μ * κ) F.sys)
    (all : ∀ u 𝒦, b.Good u 𝒦 → Sharp 𝓛 u ξ (b.μ * κ) F.sys) (k : 0 < κ) (x : 0 < ξ) (l : 5 * b.H * ξ ≤ b.ζ) (large : 18 * (h + 1) * b.μ ≤ b.M) :
    ∃ R, b.Relations F κ R := by
  obtain ⟨Γ, g, e⟩ := f.sys
  have r := f.rank_pos; have h0 := (size 0).nonneg; have H := b.large; have one : 1 ≤ b.μ := by linarith [b.le_μ]
  have p : 0 < rk Γ := pos_of_mul_pos_right (r.trans_eq (by simpa [f.rank_eq] using congrArg Sys.rank e)) F.sys.rank_nonneg
  have s (i) : 𝓛.Sized i (h * F.rank) (Fun.const E F.N ⊓ F.A) := by
    exact f.rank_eq ▸ (Sizes.hasSize_sys.1 (e ▸ ((size i).mul (.const g p)).mono (add_zero h).le)).2.2.2
  obtain ⟨Λ, ⟨lo, hi⟩, R, le, min, o, c⟩ := Sizes.exists_minimiser (Λ := 2 * (b.μ * κ)) f.neutral s (by positivity)
  have q := min.eq; have s0 := exc_nonneg (Fun.const E R) F.A
  rw [show exc (Fun.const E F.N) (Fun.const E R) = exc F.N R by simp] at q
  have key {u} (h : Sharp 𝓛 u ξ (b.μ * κ) F.sys) : ∃ m ∈ Ioc 0 (b.μ * κ), (sampledSystem₂ (𝓛.emb u F.N) (F.B u)).BalancedAt 𝓛.Q.w 1 ξ m ∧
      exc F.N R + (m + b.μ * κ) * exc (Fun.const E R) F.A ≤ (m + ξ * (2 * (2 * (b.μ * κ)))) * F.rank := by
    obtain ⟨m, i, h, Y, y, bal⟩ := e ▸ h.mul_const (size 0).isOver.source p
    have := i.1; have h := h Λ min.nonneg
    rw [Sys.hull_sys, f.rank_eq, div_le_iff₀ r, q] at h
    exact ⟨m, i, (y.close ((f.values u).reduces _)).balancedAt bal, le_trans (by gcongr; linarith [i.2]) (h.trans (by gcongr))⟩
  refine ⟨R, k, (s 1).mono (by gcongr; nlinarith), le, o _ f.source_on f.kernel_on, fun i => (c i).mono ?_, ?_, ?_, fun {u 𝒦 θ X} g ⟨t, t'⟩ i => ?_⟩
  · exact le_trans (b := 18 * h * b.μ * (κ * F.rank)) (by linarith) (by gcongr ?_ * _; linarith)
  · have := min.cost_minimiser_excess_add_le min.source
    rw [← min.eq, q, excess_self₃, f.rank_eq] at this
    exact le_trans (b := 4 * b.μ * (κ * F.rank)) (by linarith [mul_nonneg min.nonneg s0, mul_le_mul_of_nonneg_right hi r.le]) (by gcongr ?_ * _; nlinarith)
  · obtain ⟨u, h⟩ := some
    obtain ⟨m, ⟨_, i⟩, bal, h⟩ := key h
    have a := ((f.values u).reduces _).isLattice.le_hull Huge.w_mem (by simpa [f.rank_eq]) bal
    rw [Sys.hull_sys, f.rank_eq, le_div_iff₀ r] at a
    have a := a.trans (rawHull_le (by positivity) min.mem)
    rw [show exc (Fun.const E F.N) (Fun.const E R) = exc F.N R by simp] at a
    refine le_trans (b := 5 * ξ * F.rank) (le_of_mul_le_mul_left (a := b.μ * κ) ?_ (by positivity)) (by gcongr ?_ * _; nlinarith)
    linarith [mul_le_mul_of_nonneg_left i (mul_pos x r).le]
  · obtain ⟨m, ⟨m0, m1⟩, bal, h⟩ := key (all u 𝒦 g)
    have L := f.lat.trans (lat_emb f.neutral u).symm
    let N : Space 𝓛.K 𝓛.Q.P := ⟨F.sites, 𝓛.emb u F.N, F.B u, F.rank⟩
    have n : N.Valid := ⟨f.countable, (𝓛.emb u).on f.source_on, f.values_on u, fun z => by simpa [L] using (f.amb u).rank_eq z, r⟩
    rw [show (F.amb u).share 𝓛.Q.w θ X = N.share 𝓛.Q.w (fun _ => θ) X by simp only [Amb.share, Form.amb, L]; rfl]
    rw [L] at i ⊢
    have h₁ := n.len_le (m := fun _ => θ) (bal.mono t le_rfl) (fun _ => ⟨by positivity, le_rfl⟩) (N.zero_le θ (𝓛.emb u R)) i
    have h₂ := n.share_rel_le 𝓛.Q.w (m := fun _ => θ) (𝓛.emb u R) fun _ => le_rfl
    have h₃ : len N.lat (N.zero θ (𝓛.emb u R)) ≤ θ * exc F.N R := (len_le_mul_excess (by positivity) le_sup_right le_sup_left).trans (by simp [N])
    have h₄ := n.share_nonneg 𝓛.Q.w (fun _ => θ) X (.of_le i)
    rw [(f.values u).share_emb Huge.w_mem, ← mul_div_assoc, le_div_iff₀ r] at h₂
    simp only [Weight.const, Weight.IsMean.mass_eq, show N.rank = F.rank from rfl] at h₁
    refine le_trans (b := len X (N.zero θ (𝓛.emb u R))) (len_mono le_rfl (sup_le (inf_le_right.trans le_sup_right) le_sup_left) (by have : X ≤ N.lat := i; within)) ?_
    have t0 : 0 ≤ θ := by positivity
    have h₅ : 5 * θ * ξ ≤ b.ζ := le_trans (by gcongr) l
    linear_combination h₁ + m * h₂ + h₃ + θ * h + b.μ * κ * F.rank * h₅ + θ * b.μ * κ * s0 + F.rank * (N.share 𝓛.Q.w (fun _ => θ) X + θ * ξ) * m1

end RankTwoForms.Lift
