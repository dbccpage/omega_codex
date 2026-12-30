import Gln.GaussianModel.RankTwo.Points.Rows.IntegralMatrixAction
import Gln.GaussianModel.RankTwo.Points.Rows.DiscModule
import Gln.GaussianModel.RankTwo.Points.Line.Defs

noncomputable section
namespace RankTwoForms.Points.Rows
open GaussianFoundations GaussianFoundations.Motives Maass Planes Filter Finset Lin.Sub
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {Q : Width τ} [Q.Linear] {Φ : Frame W Q} {α β κ : Type} [Finite κ] {ε θ k v E : ℝ}

theorem exists_least (g : α → ℝ) (s : Finset α) (m : ℕ) : ∃ b : Finset α, #b ≤ m ∧ ∀ a ∈ s, a ∉ b → m ≤ #{c ∈ s | g c ≤ g a} := by
  refine ⟨{a ∈ s | #{c ∈ s | g c ≤ g a} < m}, ?_, by simp +contextual⟩
  obtain e | n := eq_empty_or_nonempty {a ∈ s | #{c ∈ s | g c ≤ g a} < m}
  · rw [e]; simp
  obtain ⟨a, h, k⟩ := exists_max_image _ g n
  exact (card_le_card fun c m => mem_filter.2 ⟨(mem_filter.1 m).1, k c m⟩).trans (mem_filter.1 h).2.le

variable (Φ) in
def GoodLine (A : Qbar → L.Sub Unit) (ε E : ℝ) (b n : ℕ) : Prop := ∃ T : Finset Qbar, #T ≤ b ∧ ∀ (κ : Type) [Finite κ] (S U : Finset Qbar), #S ≤ n → U ⊆ S →
  Disjoint U T → Line.rankOn Φ.toActs κ (#U * ε) ⊤ A S id (fun _ => ε) ≤ ε * ∑ z ∈ U, (1 - rk (A z)) + E

namespace Depth
variable [Sheaves L] [Places L] (D : Depth W) {A : Qbar → L.Sub Unit} {Y Z : D.lin.Sub Unit} {S U : Finset Qbar}

variable (Φ κ) in
abbrev van (ε : ℝ) (A : Qbar → L.Sub Unit) (S : Finset Qbar) : D.lin.Sub κ := zeros κ (D.acts Φ) ε S id fun z => D.red (A z)

variable (Φ κ) in
def ideal (ε t : ℝ) (A : Qbar → L.Sub Unit) (S : Finset Qbar) (a : Qbar) : D.lin.Sub κ :=
  ((D.acts Φ).rem κ (Q.root a t)).ker ⊔ D.red (Line.conditions Φ.toActs κ A S id fun _ => ε)

structure Spread (U : Finset Qbar) : Prop where
  powers : ∀ z ∈ U, Powers (IntegralAtPrime W D.p) z
  distinct : (U : Set Qbar).Pairwise (Distinct (IntegralAtPrime W D.p))

variable {D}

theorem Spread.mono (h : D.Spread U) (l : S ⊆ U) : D.Spread S := ⟨fun z m => h.1 z (l m), h.2.mono l⟩

theorem excess_hermite {s : Finset α} {c : α → Qbar} {B : α → D.lin.Sub Unit} (p : ∀ j ∈ s, Powers (IntegralAtPrime W D.p) (c j))
    (d : (s : Set α).Pairwise fun j k => Distinct (IntegralAtPrime W D.p) (c j) (c k)) (e : 0 ≤ ε) (l : #s * ε ≤ v) (l' : v ≤ Nat.card κ) (y : On Φ.sitesᶜ Y)
    (b : ∀ j, On Φ.sitesᶜ (B j)) : exc ((D.acts Φ).polys κ v ⊓ Y.pow κ) (zeros κ (D.acts Φ) ε s c B) = ε * ∑ j ∈ s, exc Y (B j) := by
  rw [zeros, excess_chineseRemainder p d e l l' (fun j m x h => by simp_all [Acts.jet_eq_rem _ (p j m) e]) (D.stable Φ y), mul_sum]
  refine sum_congr rfl fun j m => ?_
  have : (1 : ℝ) ≤ #s := mod_cast card_pos.2 ⟨j, m⟩
  have : ε ≤ Nat.card κ := by nlinarith
  rw [← excess_image₄, image_jet (p j m) e (D.stable Φ y), excess_eq_rank_sub_rank_inf₂, inf_assoc, ← pow_inf, D.rk_polys_inf Φ y e this,
    D.rk_polys_inf Φ (Class.inf _ y (b j)) e this, excess_eq_rank_sub_rank_inf₂, mul_sub]

theorem red_le_van (p : ∀ z ∈ U, Powers (IntegralAtPrime W D.p) z) (l : U ⊆ S) : D.red (Line.conditions Φ.toActs κ A S id fun _ => ε) ≤ D.van Φ κ ε A U :=
  Finset.le_inf fun z n x m => by
    have := (Φ.reducesAt_jet (κ := κ) (ε := ε) power_one_nonneg D.lies (mul_pos D.lies D.pos) (p z n)).mapsTo
      (X := Line.conditions Φ.toActs κ A S id fun _ => ε) (Y := (A z).pow κ) (fun _ h => Lin.Map.mem_preimage.1 (mem_finsetInf.1 h z (l n))) x m
    rw [Lax.map_pow] at this; exact Lin.Map.mem_preimage.2 this

theorem exc_vanishing_le (u : D.Spread U) (l : U ⊆ S) (e : 0 ≤ ε) (c : #U * ε ≤ Nat.card κ) (y : On Φ.sitesᶜ Y)
    (z : On Φ.sitesᶜ Z) (a : ∀ z, On Φ.sitesᶜ (A z)) (hk : 0 ≤ k) (kill : (D.scalar Φ k).image Y ≤ Z) (hE : 0 ≤ E)
    (b : Line.rankOn Φ.toActs κ (#U * ε) ⊤ A S id (fun _ => ε) ≤ ε * ∑ z ∈ U, (1 - rk (A z)) + E) :
    let P := (D.acts Φ).polys κ (#U * ε)
    exc (P ⊓ (Y ⊔ Z).pow κ) (P ⊓ Z.pow κ ⊔ D.red (Line.conditions Φ.toActs κ A S id fun _ => ε)) ≤
      ε * ∑ z ∈ U, exc Y (Z ⊔ D.red (A z)) + k * Q.scale / D.Θ * E := by
  intro P
  have v : 0 ≤ #U * ε := by positivity
  let s := D.scalar Φ k
  obtain ⟨π, hπ⟩ : ∃ π : D.lin.Map κ κ, ∀ x, π x = fun j => s (fun _ => x j) () :=
    ⟨(Lin.Map.ofMat (.pull (·, ()))).comp ((s.right κ).comp (.ofMat (.pull Prod.fst))), by simp⟩
  have mem {X : D.lin.Sub κ} {x} (m : x ∈ X) : π x ∈ X := by rw [hπ]; exact D.scalar_mem Φ m
  let K := Φ.polys κ (#U * ε) ⊓ Line.conditions Φ.toActs κ A S id fun _ => ε
  have H {Y} (y : On Φ.sitesᶜ Y) := excess_hermite (κ := κ) (c := id) u.1 u.2 e le_rfl c y fun z => on_redAt (a z)
  have zy : P ⊓ Z.pow κ ≤ P ⊓ (Y ⊔ Z).pow κ := by gcongr; exact le_sup_right
  have main := exc_sup_le_exc_sup_add (π := π) (fun X => Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 (mem m)) (P := P) (K := D.red K)
    (Y := P ⊓ (Y ⊔ Z).pow κ) (Z := P ⊓ Z.pow κ) (sup_le (sup_le inf_le_left inf_le_left) ((D.red.mono inf_le_left).trans (D.red_polys Φ v).le))
    (Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 ⟨mem (X := P) m.1, Lin.Sub.mem_pow.2 fun j =>
      ((s.image_sup Y Z).trans_le (sup_le kill (Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 (D.scalar_mem Φ m))))
        (Lin.Map.mem_image.2 ⟨_, Lin.Sub.mem_pow.1 m.2 j, by rw [hπ]⟩)⟩)
    ((D.red.mono inf_le_right).trans (red_le_van u.1 l)) (D.red.mono inf_le_right)
  have h₁ := excess_sup_eq₂ (P ⊓ (Y ⊔ Z).pow κ) (P ⊓ Z.pow κ) (D.van Φ κ ε A U)
  rw [sup_of_le_left zy, H (Class.sup _ y z), H z] at h₁
  simp only [excess_sup_eq₂ Y Z, sum_add_distrib] at h₁
  have ker : π.ker = s.ker.pow κ := by ext; simp [hπ, funext_iff, Unique.forall_iff]
  have o (S) : On S s.ker := (D.on_scalar Φ S).preimage (Class.bot _)
  have h₂ := H (o _)
  simp only [excess_eq_rank_sub_rank_inf₂, rk_inf_redAt (o Φ.sites) (a _), ← mul_one_sub, ← mul_sum, D.rk_polys_inf Φ (o _) v c] at h₂
  have h₃ : exc (D.red K) (s.range.pow κ) ≤ exc (D.red K) π.range := excess_mono₃ le_rfl (Lin.Map.image_le_iff.2 fun x _ =>
    Lin.Map.mem_preimage.2 (mem_pow.2 fun j => Lin.Map.mem_image.2 ⟨fun _ => x j, trivial, by rw [hπ]⟩))
  have r : rk s.range = 1 - rk s.ker := eq_sub_of_add_eq' (by simpa using s.rk_ker_add_range)
  rw [excess_eq_rank_sub_rank_inf₂, rk_redAt_inf_pow ((D.on_scalar Φ ∅).image (Class.top _)) (by simp), Spec.rk_eq, r] at h₃
  rw [Line.rankOn, show (⊤ : L.Sub Unit).pow κ = ⊤ by simp, inf_top_eq, excess_eq_rank_sub_rank_inf₂, Φ.rk_polys v c] at b
  have : rk s.ker ≤ k * Q.scale / D.Θ := by
    rw [D.range_scalar Φ hk] at r
    obtain h | h := le_total (k * Q.scale) D.Θ
    · linarith [D.rk_ball (mul_nonneg hk Q.scale_nonneg) h]
    · linarith [rk_nonneg (D.ball (k * Q.scale)), (one_le_div D.pos).2 h]
  rw [ker] at main
  linarith [mul_le_mul_of_nonneg_left b (rk_nonneg s.ker), mul_le_mul_of_nonneg_right this hE]

theorem exists_sum_le {b n q : ℕ} {C : Finset Qbar} (g : GoodLine Φ A ε E b (#C * (n + q))) (c : D.Spread C) (u : D.Spread U) (e : 0 ≤ ε) (o : 0 ≤ θ)
    (l : θ ≤ q * ε) (y : On Φ.sitesᶜ Y) (z : On Φ.sitesᶜ Z) (a : ∀ z, On Φ.sitesᶜ (A z)) (hk : 0 ≤ k) (kill : (D.scalar Φ k).image Y ≤ Z) (hE : 0 ≤ E)
    (w : #C * q * ε ≤ Nat.card κ) : ∃ T : Finset Qbar, #T ≤ b + #C * q ∧ ∀ x ∈ U, x ∉ T → ∀ s ⊆ C, ∀ S : Qbar → Finset Qbar, (∀ j, #(S j) ≤ n) →
      ∑ j ∈ s, exc (Y.pow κ) (Z.pow κ ⊔ D.ideal Φ κ ε θ A (S j) j) ≤ #s * (q * ε * exc Y (Z ⊔ D.red (A x))) + k * Q.scale / D.Θ * E := by
  classical
  obtain ⟨T, t, g⟩ := g
  obtain ⟨T', t', least⟩ := exists_least (fun x => exc Y (Z ⊔ D.red (A x))) (U \ T) (#C * q)
  refine ⟨T ∪ T', (card_union_le ..).trans (add_le_add t t'), fun x m n' s sc S card => ?_⟩
  have cs := card_le_card sc
  obtain ⟨V, sub, v⟩ := exists_subset_card_eq ((Nat.mul_le_mul_right q cs).trans (least x (by simp_all) (by simp_all)))
  simp only [subset_iff, mem_filter, Finset.mem_sdiff] at sub
  have w : #V * ε ≤ Nat.card κ := le_trans (by rw [v]; push_cast; gcongr) w
  have u := u.mono (S := V) fun _ m => (sub m).1.1
  have main := exc_vanishing_le (S := s.biUnion S ∪ V) u
    subset_union_right e w y z a hk kill hE (g κ _ V (by grw [card_union_le, card_biUnion_le_card_mul _ _ n fun j _ => card j, v, cs, mul_add])
      subset_union_right (disjoint_left.2 fun _ m => (sub m).1.2))
  have H {Y} (y : On Φ.sitesᶜ Y) := excess_chineseRemainder (c := id) (V := fun j => D.ideal Φ κ ε θ A (S j) j) (c.mono sc).1 (c.mono sc).2 o
    (by rw [v, Nat.cast_mul, mul_assoc]; gcongr) w (fun _ _ => le_sup_left) (D.stable Φ y)
  have h := excess_sup_eq₂ ((D.acts Φ).polys κ (#V * ε) ⊓ (Y ⊔ Z).pow κ) ((D.acts Φ).polys κ (#V * ε) ⊓ Z.pow κ) (s.inf fun j => D.ideal Φ κ ε θ A (S j) j)
  rw [sup_of_le_left (by gcongr; exact le_sup_right), H (Class.sup _ y z), H z] at h
  conv_lhs at h => simp only [pow_sup, excess_sup_eq₂, sum_add_distrib]
  rw [add_right_cancel h]
  refine ((excess_mono₃ le_rfl (sup_le_sup_left ?_ _)).trans main).trans ?_
  · exact Finset.le_inf fun j m => le_sup_of_le_right (D.red.mono (inf_mono ((subset_biUnion_of_mem S m).trans subset_union_left)))
  · grw [sum_le_card_nsmul V _ _ fun _ m => (sub m).2]; simp [v, le_of_eq, mul_assoc, mul_left_comm]

end Depth
end RankTwoForms.Points.Rows
