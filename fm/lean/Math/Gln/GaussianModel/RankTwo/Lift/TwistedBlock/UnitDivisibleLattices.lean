import Gln.GaussianModel.RankTwo.Lift.TwistedBlock.Defs
import Gln.GaussianModel.RankTwo.Lift.MatchedUnits.Defs

noncomputable section

namespace RankTwoForms.Lift.Kit

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} (𝒦 : Kit K P) {F B M N N' : Amb K P} {S U : Set Site} {A X Y Z I R g : K.Mod Unit}
  {Θ e m t σ s μ Λ : ℝ} {j k : Bool}

def LiesInModPowOnPage (Θ : ℝ) (j : Bool) (B : Amb K P) (A X : K.Mod Unit) : Prop := ∃ I ≤ B.source, B.share (𝒦.page j) Θ I ≤ 2 * 𝒦.η ∧ X ≤ A ⊔ I

def Over (N N' : Amb K P) : Prop := ∃ L V Q : Amb K P, L.Valid ∧ V.Valid ∧ Q.IsConst ∧ Disjoint L.sites Q.sites ∧ V.sites ⊆ Q.sites ∧
  Q.source ≤ V.source ∧ Q.rank / V.rank ≤ 𝒦.H ∧ L * Q = N ∧ L * V = N'

structure Thin (Θ m t Λ : ℝ) (k : Bool) (N N' : Amb K P) : Prop where
  matrix : 𝒦.Over N N'
  mem : Λ ∈ Set.Icc 0 (𝒦.H ^ 20)
  dim_le {F θ Y} : 𝒦.Outer F → Disjoint F.sites N.sites → (F * N).size ≤ m ^ 6 → θ ∈ Set.Icc 0 Θ → Y ≤ (F * N).source →
    𝒦.dim (F * N) θ Y ≤ (t + F.deg k) * (F * N).deg (!k) * (F * N).share 𝒦.w θ Y + Λ * (F * N').share 𝒦.w θ Y + 1

def Branch (Θ e m t : ℝ) (j k : Bool) (B : Amb K P) (U : Set Site) (X : K.Mod Unit) : Prop := ∃ N N' M S g Λ, N * M = B ∧
  𝒦.Divisor Θ e M S g ∧ 𝒦.Thin Θ m t Λ k N N' ∧ 𝒦.LiesInModPowOnPage Θ j B (N.source * g) X ∧ Λ * (N' * M).share 𝒦.w Θ X ≤ 1 ∧
  𝒦.Late N ∧ N.gen = 2 ∧ M.gen ≤ 1 ∧ Disjoint N.sites S ∧ N.sites ∪ S ⊆ U ∧ ∀ i, 4 * Θ ≤ N.deg i

variable {𝒦}

theorem _root_.RankTwoForms.Lift.Amb.share_move_eq (n : N.Valid) {p : Equiv.Perm Site} (h : ∀ s ∈ N.sites, p s = s) (w θ X) :
    N.share w θ (move p X) = N.share w θ X := by
  have this (z) : move p (vanish N.source N.kernel (fun _ => θ) z) = _ := Lies.fixed (Lies.vanish n.lies (n.kernel_on z)) h
  rw [Amb.share, Amb.share, ← w.lenShare_move p _ X]
  simp only [this]

namespace LiesInModPowOnPage

theorem mono (h : 𝒦.LiesInModPowOnPage Θ j B A X) (l : Y ≤ X) : 𝒦.LiesInModPowOnPage Θ j B A Y := h.imp fun _ ⟨a, b, c⟩ => ⟨a, b, l.trans c⟩

theorem mul (h : 𝒦.LiesInModPowOnPage Θ j B A X) (F : Amb K P) (c : U.Countable) (b : B.Valid := by amb) (f : F.Valid := by amb) (u : B.sites ⊆ U := by sites)
    (d : Disjoint F.sites U := by sites) (a : Lies U A := by sites) (x : Lies U X := by sites) :
    𝒦.LiesInModPowOnPage Θ j (F * B) (F.source * A) (F.source * X) := by
  obtain ⟨I, i, s, l⟩ := h
  obtain ⟨T, t, o⟩ := exists_lies I
  obtain ⟨p, fix, off⟩ := exists_perm_disjoint c t f.countable d
  have := Lies.image o p
  rw [← move_le_move_iff (g := p)] at i l
  rw [Lies.fixed (Lies.mono b.lies u) fix] at i
  rw [Hom.map_sup, Lies.fixed a fix, Lies.fixed x fix] at l
  rw [← Amb.share_move_eq b fun s h => fix s (u h)] at s
  generalize move p I = J at *
  refine ⟨F.source * J, by amb, by rwa [F.share_source_mul _ B Θ J], ?_⟩
  rw [← mul_sup_eq]; gcongr

end LiesInModPowOnPage

namespace Over

theorem refl (n : N.Valid) : 𝒦.Over N N :=
  ⟨N, 1, 1, n, .one, .one, by simp, subset_rfl, le_rfl, by simpa using 𝒦.one_le, mul_one N, mul_one N⟩

variable (h : 𝒦.Over N N')
include h

theorem facts : N'.Valid ∧ N'.sites ⊆ N.sites ∧ N.source ≤ N'.source := by
  obtain ⟨L, V, Q, l, v, q, d, u, i, r, rfl, rfl⟩ := h
  amb

theorem mul (F : Amb K P) (f : F.Valid := by amb) (o : Disjoint F.sites N.sites := by sites) : 𝒦.Over (F * N) (F * N') := by
  obtain ⟨L, V, Q, l, v, q, d, u, i, r, rfl, rfl⟩ := h
  exact ⟨F * L, V, Q, by amb, v, q, by sites, u, i, r, mul_assoc .., mul_assoc ..⟩

theorem mul' (F : Amb K P) (f : F.Valid := by amb) (o : Disjoint F.sites N.sites := by sites) : 𝒦.Over (N * F) (N' * F) := by
  simpa only [mul_comm F] using h.mul F

theorem share_le (x : X ≤ N.source) (l : N.share 𝒦.w s X ≤ 𝒦.η) : N'.share 𝒦.w s X ≤ 𝒦.H * 𝒦.η := by
  obtain ⟨L, V, Q, _, v, q, d, u, i, r, rfl, rfl⟩ := h
  exact (L.share_le_const _ V Q s X).trans (mul_le_mul r l ((L * Q).share_nonneg _ s X) 𝒦.H_pos.le)

theorem exists_quotient (M Q : Amb K P) (s Z) (r : Q.rank = M.rank) (df : M.deficit 𝒦.w s Q.source ≤ 𝒦.H ^ 9 * 𝒦.η) (n : 𝒦.Frame N := by amb)
    (m : M.Valid := by amb) (q : Q.IsConst := by amb) (f : 𝒦.Frame (N * M) := by amb) (g : M.gen ≤ N.gen := by degs)
    (hs : s ∈ Set.Icc 0 𝒦.H := by degs) (d : Disjoint N.sites (M.sites ∪ Q.sites) := by sites) (i : Q.source ≤ M.source := by amb)
    (z : Z ≤ (N * M).source := by amb) : ∃ Y ≤ (N * Q).source,
    𝒦.dim (N * M) s Z ≤ 𝒦.length (N * M) Z (N.source * Q.source ⊔ 𝒦.zero (N * M) s) + 𝒦.dim (N * Q) s Y + 𝒦.H ^ 2 * 𝒦.η ∧
    (∀ j, (N * Q).share (𝒦.page j) s Y ≤ (N * M).share (𝒦.page j) s Z + 2 * (𝒦.H ^ 9 * 𝒦.η)) ∧
    (N' * Q).share 𝒦.w s Y ≤ (N' * M).share 𝒦.w s Z + 2 * (𝒦.H ^ 9 * 𝒦.η) := by
  obtain ⟨Y, y, y', hY⟩ : ∃ Y, Y ≤ Z ⊔ 𝒦.zero (N * M) s ∧ Y ≤ (N * Q).source ∧ _ + 𝒦.dim (N * M) s Y = _ :=
    ⟨_, inf_le_left, inf_le_right, 𝒦.dim_modular (N * M) s Z (N.source * Q.source)⟩
  refine ⟨Y, y', ?_, fun j => ?_, ?_⟩
  · linarith [𝒦.dim_sup_eq (N * M) s Z (N.source * Q.source), 𝒦.dim_le_const N M Q s Y r]
  · linarith [N.share_const_le (𝒦.page j) M Q s Y r, (N * M).share_le_of_le_sup (𝒦.page j) s y, f.proportion_part_zero j s, 𝒦.η_le 9,
      𝒦.deficit_part_le j M s Q.source]
  · have o := h.mul' M
    obtain ⟨_, _, _⟩ := h.facts
    obtain ⟨_, -, l⟩ := o.facts
    have z' : 𝒦.zero (N * M) s ≤ _ := Data.zero_le hs.1
    linarith [N'.share_const_le 𝒦.w M Q s Y r (l := y'.trans (h.mul' Q).facts.2.2), o.share_le z' (f.share_zero s),
      (N' * M).share_le_of_le_sup 𝒦.w s y (l := z.trans l) (l' := z'.trans l), 𝒦.error_mono (k := 1) (l := 9) (by norm_num)]

end Over

theorem dim_le_of_divisible (div : 𝒦.HasDivision) (h : 𝒦.Scale m) (u : 𝒦.Divisor Θ e M S g) (o : 𝒦.Over N N') (hΘ : Θ ∈ Set.Icc 2 m)
    (n : 𝒦.Late N) (gen : M.gen < N.gen) (d : Disjoint N.sites S) (deg : ∀ i, 4 * Θ ≤ N.deg i) (size : (N * M).size ≤ 𝒦.H / 2)
    (σ0 : 0 ≤ σ) (s0 : 0 ≤ s) (σs : σ + s ≤ Θ) (z : Z ≤ (N * M).source) (i : I ≤ (N * M).source) (l : twist σ Z ≤ N.source * g ⊔ I)
    (hI : (N * M).share (𝒦.page j) Θ I ≤ 3 * 𝒦.η) (hZ : (N * M).share (𝒦.page !j) s Z ≤ 𝒦.η) (hμ : μ ∈ Set.Icc 0 𝒦.H)
    (hΛ : Λ ∈ Set.Icc 0 (𝒦.H ^ 20)) (thin : ∀ (Q : Amb K P) Y, Q.IsConst → Q.sites ⊆ S → Y ≤ (N * Q).source →
      𝒦.dim (N * Q) s Y ≤ μ * (N * Q).share 𝒦.w s Y + Λ * (N' * Q).share 𝒦.w s Y + 1) :
    𝒦.dim (N * M) s Z ≤ μ * (N * M).share 𝒦.w s Z + Λ * (N' * M).share 𝒦.w s Z + 4 * Θ * e * N.tot + 2 * Θ ^ 2 * M.tot + 99 * Θ ^ 3 + 2 := by
  have near := div j u hΘ.1 (by rw [mul_comm]; exact h.error_le_one _) n gen d deg size σ0 s0 σs z i l
  obtain ⟨pl, c, sub, lies, le, rank, points, -⟩ := u
  have := h.le_H
  have q : (Amb.const S g : Amb K P).IsConst :=
    Amb.isConst_const c lies (le.trans (Data.Plain.valid pl).integral) (rank ▸ (Data.Plain.valid pl).rank_pos)
  have df : M.deficit 𝒦.w s g ≤ 𝒦.H ^ 9 * 𝒦.η := (Amb.deficit_mono (N := M) (t := 𝒦.H) _ (by degs) (le_refl g)).trans (by rw [M.deficit_eq]; linarith)
  obtain ⟨Y, y, hY, pages, b⟩ := o.exists_quotient M (.const S g) s Z rank df
  have a : (N * .const S g).share 𝒦.w s Y ≤ (N * M).share 𝒦.w s Z + 4 * (𝒦.H ^ 9 * 𝒦.η) := by
    simp only [← 𝒦.share_page_add_share_page_not j]; linarith [pages j, pages !j]
  have th := thin _ Y q subset_rfl y
  rw [Amb.const_source] at hY
  have := 𝒦.H_pos
  have := 𝒦.η_pos
  obtain ⟨μ0, μ1⟩ := hμ
  obtain ⟨Λ0, Λ1⟩ := hΛ
  grw [a, b] at th
  grw [σs, hI, hZ] at near
  have : (μ + Λ) * (𝒦.H ^ 9 * 𝒦.η) ≤ (𝒦.H + 𝒦.H ^ 20) * (𝒦.H ^ 9 * 𝒦.η) := by gcongr
  linarith [h.tiny 2, h.tiny 9, h.tiny 10, h.tiny 29, show 0 ≤ Λ * (𝒦.H ^ 9 * 𝒦.η) by positivity]

structure Piece (𝒦 : Kit K P) (Θ σ s : ℝ) (j : Bool) (B : Amb K P) (X R Z : K.Mod Unit) : Prop where
  σ_nonneg : 0 ≤ σ
  s_nonneg : 0 ≤ s
  add_le : σ + s ≤ Θ
  le : Z ≤ B.source
  rel_le : R ≤ B.source
  share_rel : B.share 𝒦.w Θ R ≤ 𝒦.η
  twist_le : twist σ Z ≤ X ⊔ R
  off : B.share (𝒦.page !j) s Z ≤ 𝒦.η

theorem Branch.coarse (b : 𝒦.Branch Θ e m t j k B U X) (div : 𝒦.HasDivision) (h : 𝒦.Scale m) (hΘ : Θ ∈ Set.Icc 2 m) (e0 : 0 ≤ e)
    (ht : t + F.deg k ∈ Set.Icc 0 m) (c : U.Countable) (lies : Lies U X) (x : X ≤ B.source) (f : 𝒦.Outer F) (d : Disjoint F.sites U)
    (size : (F * B).size ≤ m ^ 6) (z : 𝒦.Piece Θ σ s j (F * B) (F.source * X) R Z) :
    𝒦.dim (F * B) s Z ≤ (t + F.deg k) * (F * B).deg (!k) * (F * B).share 𝒦.w s Z + 4 * Θ * e * (F * B).tot + 2 * Θ ^ 2 * B.tot + 99 * Θ ^ 3 + 4 := by
  obtain ⟨N, N', M, S, g, Λ, rfl, u, thin, page, sol, n, gen, gen', dS, sub, deg⟩ := b
  obtain ⟨σ0, s0, σs, z, r, hR, l, off⟩ := z
  obtain ⟨pl, -, sub', lies', -⟩ := id u
  have := f.plain
  obtain ⟨n', sub'', -⟩ := thin.matrix.facts
  have x' := x.trans (thin.matrix.mul' M).facts.2.2
  have o := (thin.matrix.mul' M).mul F
  obtain ⟨v, -, i'⟩ := o.facts
  have r' := r.trans i'
  have solZ : (F * (N' * M)).share 𝒦.w s Z ≤ (N' * M).share 𝒦.w Θ X + 𝒦.H * 𝒦.η := by
    have z' := z.trans i'
    grw [← (F * (N' * M)).share_twist _ σ s Z, σs, (F * (N' * M)).share_le_of_le_sup _ Θ l, o.share_le r hR, F.share_source_mul _ (N' * M) Θ X]
  obtain ⟨I, i, hI, le⟩ := page.mul F c
  have hμ : (t + F.deg k) * (F * N).deg (!k) ∈ Set.Icc 0 𝒦.H :=
    ⟨mul_nonneg ht.1 (by degs), (mul_le_mul ht.2 (show _ ≤ m ^ 6 by degs) (by degs) (by degs)).trans (by linarith [h.pow_le_H 7])⟩
  have key := dim_le_of_divisible (I := I ⊔ R) (Z := Z) (j := j) div h u (thin.matrix.mul F) hΘ f.late (by degs) (by sites) (fun i => by degs [deg i])
    (by rw [mul_assoc]; linarith [h.pow_le_H 7, h.mul_pow_le 6 7, 𝒦.H_pos]) σ0 s0 σs (by rwa [mul_assoc]) (by rw [mul_assoc]; exact sup_le i r)
    (by rw [Amb.mul_source, mul_assoc, ← sup_assoc]; exact l.trans (sup_le_sup_right le _))
    (by rw [mul_assoc]; linarith [(F * (N * M)).share_sup_le (𝒦.page j) Θ I R, 𝒦.proportion_part_le j (F * (N * M)) Θ R]) (by rwa [mul_assoc]) hμ thin.mem
    fun Q Y q _ y => by
      rw [mul_right_comm F] at y
      simpa only [mul_right_comm F Q, Amb.mul_deg, q.deg, add_zero] using thin.dim_le (F := F * Q) (θ := s) f.mul (by sites) (by degs) (by degs) y
  rw [mul_assoc F, mul_assoc F] at key
  obtain ⟨Λ0, Λ1⟩ := thin.mem
  have := (F * (N * M)).share_nonneg 𝒦.w s Z
  have := ht.1
  have := 𝒦.H_pos
  have := 𝒦.η_pos
  have : 0 ≤ Θ := by degs
  grw [solZ, show (F * N).deg (!k) ≤ (F * (N * M)).deg (!k) by degs, show (F * N).tot ≤ (F * (N * M)).tot by degs, show M.tot ≤ (N * M).tot by degs] at key
  have : Λ * (𝒦.H * 𝒦.η) ≤ 𝒦.H ^ 20 * (𝒦.H * 𝒦.η) := by gcongr
  linarith [h.tiny 21]

end RankTwoForms.Lift.Kit
