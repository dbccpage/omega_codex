import Gln.GaussianModel.RankTwo.Leaf.JetValueComparison.OrderHeightBoundShort
import Gln.GaussianModel.RankTwo.Leaf.JetValueComparison.PolynomialValues

noncomputable section
namespace RankTwoForms.Leaf.JetValueComparison
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology Finset ValuedField

variable {τ : Scale} {F : Lin} [Tensor F] {α β : Type} {𝒜 : Line τ F} {𝓕 : Functions 𝒜} (H : Heights 𝓕) {A B T : Pt → F.Sub Unit} {o o' a c δ : ℝ}
  {θ : Angle} {S : Set Site}

structure View where
  K : Lin
  [tensor : Tensor K]
  [valued : ValuedField K]
  V : Place 𝓕 K
  jensen : V.Jensen H
  O : Origin V
attribute [instance] View.tensor View.valued

structure Stage extends View H where
  v : ℕ
  ε : ℚ
  pos : 0 < (ε : ℝ)
  half : 2 * (ε : ℝ) ≤ v

def late : Filter (Stage H) := (atTop.curry (𝓝[>] 0)).comap fun x => (x.v, (x.ε : ℝ))

variable {H}

theorem eventually_stage_of_eventually_atTop {p : ℕ → ℝ → Prop} (h : ∀ᶠ v in atTop, ∀ᶠ ε in 𝓝[>] 0, p v ε) : ∀ᶠ x in late H, p x.v x.ε :=
  tendsto_comap.eventually (p := fun q : ℕ × ℝ => p q.1 q.2) h

variable (𝒜) in
def Off (A : Pt → F.Sub Unit) : Prop := ∀ z, On 𝒜.sitesᶜ (A z)

theorem excess_zeros_sup_pow_eq_mul {v : ℕ} {ε : ℝ} (y) (p : 0 ≤ ε) (l : ε ≤ v) {A B : F.Sub Unit} (a : On 𝒜.sitesᶜ A) (b : On 𝒜.sitesᶜ B) :
    exc (𝒜.zeros v y ε ⊔ A.pow _) (𝒜.zeros v y ε ⊔ B.pow _) = ε * exc A B := by
  have := 𝒜.on_zeros v y ε
  rw [exc, exc, ← sup_sup_distrib_left, ← pow_sup, rk_sup_pow (by sites), rk_sup_pow (by sites), 𝒜.rk_zeros p l, Nat.card_fin]; ring

namespace Stage
variable (x : Stage H) {Γ Δ : F.Sub (Fin x.v)}

def spread (A : Pt → F.Sub Unit) (z : Pt) : F.Sub (Fin x.v) := 𝒜.zeros x.v z.2 x.ε ⊔ (A z).pow _

def lack (o : ℝ) (Γ : F.Sub (Fin x.v)) (A : Pt → F.Sub Unit) (θ : Angle) : ℝ := x.O.short (x.spread A) Γ o θ / x.ε

theorem le : (x.ε : ℝ) ≤ x.v := by linarith [x.pos, x.half]

theorem v_pos : (0 : ℝ) < x.v := x.pos.trans_le x.le

theorem excess_top_zeros (y) : exc ⊤ (𝒜.zeros x.v y x.ε) = x.ε := by simp [exc, 𝒜.rk_zeros x.pos.le x.le]

theorem corank_emb_zeros (y) : exc ⊤ (x.V.emb (𝒜.zeros x.v y x.ε)) = x.ε := by simpa [exc] using x.excess_top_zeros y

@[fun_prop] theorem bdd_lack {P : Type} (A : P → Pt → F.Sub Unit) (Γ : P → F.Sub (Fin x.v)) (θ : P → Angle) : Bdd fun p => x.lack o (Γ p) (A p) (θ p) :=
  (bdd_short ..).div_const _

theorem grows (o Γ A θ) : Grows x.O θ (fun q => len (lat (x.V.emb Γ)) (ball (o * q.1) ⊔ sub (x.V.emb (x.spread A q.2)))) (x.ε * x.lack o Γ A θ) := by
  rw [lack, mul_div_cancel₀ _ x.pos.ne']; exact JetValueComparison.grows ..

theorem lack_nonneg : 0 ≤ x.lack o Γ A θ := div_nonneg (short_nonneg _) x.pos.le

theorem lack_mono (l : Γ ≤ Δ) : x.lack o Γ A θ ≤ x.lack o Δ A θ := div_le_div_of_nonneg_right (short_mono _ l) x.pos.le

theorem lack_sup (p : 0 < o) : x.lack o (Γ ⊔ Δ) A θ ≤ x.lack o Γ A θ + x.lack o Δ A θ :=
  (div_le_div_of_nonneg_right (short_sup _ p) x.pos.le).trans_eq (add_div ..)

theorem lack_convex (p : 0 < o) (l : o ≤ o') : x.lack o Γ A θ ≤ o * (x.lack o' Γ A θ / o') := by
  have := p.trans_le l; have := x.pos
  unfold lack; field_simp; linarith [short_convex x.O (A := x.spread A) (Y := Γ) (θ := θ) p l]

theorem lack_rotate (o Γ A φ θ) : x.lack o Γ (fun z => A (z + (φ, 0))) θ = x.lack o Γ A (θ + φ) := by
  unfold lack spread; simp [← short_rotate]

theorem lack_le_add (p : 0 ≤ o) (a : Off 𝒜 A) (b : Off 𝒜 B) (h : ∀ᶠ z in generic, exc (A z) (B z) ≤ c) : x.lack o Γ B θ ≤ x.lack o Γ A θ + o * c := by
  have := x.pos
  unfold lack
  grw [short_le_add (A := x.spread A) (B := x.spread B) (c := x.ε * c) _ p (h.mono fun z h => (excess_zeros_sup_pow_eq_mul _ x.pos.le x.le (a z) (b z)).trans_le (by gcongr))]
  apply le_of_eq; field_simp

theorem lack_le (p : 0 ≤ o) (h : ∀ᶠ z in generic, exc Γ (x.spread A z) ≤ c * x.ε) : x.lack o Γ A θ ≤ o * c :=
  (div_le_iff₀ x.pos).2 ((short_le _ p h).trans_eq (mul_assoc ..).symm)

theorem lack_zeros (p : 0 ≤ o) (l : o + x.ε ≤ a) : x.lack o (𝒜.zeros x.v 0 a) A θ ≤ 0 :=
  nonpos_of_mul_nonpos_right ((x.grows ..).le (.level 0) (.of_forall fun z t q e => (len_of_le <| by
    grw [lat_zeros_le x.V e q (by linarith [x.pos]) x.pos.le]; gcongr; exacts [by linarith, le_sup_left]).trans_le (by simp))) x.pos

theorem mul_lack_le {Γ'} (l : o + x.ε ≤ x.v) {k : ℕ} (h : IsIdeal 𝒜 Γ) (d : ∀ y, ∀ j ≤ k, (𝒜.mulBy x.v x.v y x.ε ^ j).image Γ' ≤ Δ) :
    k * (x.ε * x.lack o Γ A θ) ≤ k * (x.ε * x.lack o Δ A θ) + (k * x.ε + 2 * x.v) * exc Γ Γ' :=
  ((x.grows ..).mul _).le (((x.grows ..).mul _).add (.level _)) <| .of_forall fun _ _ q e =>
    (mul_len_ideal x.V e q (mod_cast x.pos.le) l h le_sup_left (d _)).trans_eq (by rw [mul_right_comm]; rfl)

theorem lack_ideal (p : 0 < o) (l : o + x.ε ≤ a) (l' : a ≤ x.v) (h : IsIdeal 𝒜 Γ) (h' : IsIdeal 𝒜 Δ) :
    x.lack o Γ A θ ≤ x.lack o Δ A θ + exc Γ (Δ ⊔ 𝒜.zeros x.v 0 a) := by
  have i := h'.sup (isIdeal_zeros 𝒜 l')
  have b := (x.lack_sup (Γ := Δ) (A := A) (θ := θ) p).trans (add_le_of_nonpos_right (x.lack_zeros p.le l))
  grw [← b]
  generalize Δ ⊔ _ = Δ at i
  by_contra! n
  obtain ⟨k, n⟩ := exists_lt_nsmul (mul_pos x.pos (sub_pos.2 n)) (2 * x.v * exc Γ Δ)
  have := x.mul_lack_le (A := A) (θ := θ) (k := k) (Γ' := Δ) (Δ := Δ) (l.trans l') h fun y j l => by
    clear l; induction j with
    | zero => simp
    | succ j h => rw [pow_succ']; exact (Lin.Map.image_comp ..).trans_le ((Lin.Map.image_mono _ h).trans (i ..))
  rw [nsmul_eq_mul] at n; linarith

theorem lack_le_add_excess (p : 0 < o) (l : o + x.ε ≤ x.v) (h : IsIdeal 𝒜 Γ) (h' : IsIdeal 𝒜 Δ) : x.lack o Γ A θ ≤ x.lack o Δ A θ + exc Γ Δ := by
  grw [x.lack_ideal p l le_rfl h h', ← le_sup_left]

theorem continuous_lack {Γ : Angle → F.Sub (Fin x.v)} (p : 0 < o) (l : o + x.ε ≤ x.v) (f : 𝓕.Fn A) (h : ∀ θ, IsIdeal 𝒜 (Γ θ)) (c : Continuous Γ) (ψ) :
    Continuous fun θ => x.lack o (Γ θ) A (θ + ψ) := continuous_diag (f := (x.lack o · A)) c zero_le_one
  (fun _ => (continuous_short _ ((Functions.Fn.zeros _ x.pos).sup f.pow) p.le _).div_const _) (fun a b _ => by simpa using x.lack_le_add_excess p l (h a) (h b)) ψ

theorem lack_pow {Y} (y : On 𝒜.sitesᶜ Y) (a : Off 𝒜 A) : x.lack o (Y.pow _) A θ = x.O.short A Y o θ := by
  refine mul_left_cancel₀ x.pos.ne' (tendsto_nhds_unique (x.grows ..) (Tendsto.congr (fun q => ?_) ((JetValueComparison.grows x.O A Y o θ).mul x.ε)))
  have := a q.2; have := 𝒜.on_zeros x.v q.2.2 x.ε
  have := len_pow_sup (lat (x.V.emb Y)) (ball (o * q.1) ⊔ sub (x.V.emb (A q.2))) (x.V.emb (𝒜.zeros x.v q.2.2 x.ε)) (by within)
    (by sites [x.V.emb.on y, x.V.emb.on this]) (by sites [x.V.emb.on (a q.2), x.V.emb.on this])
  simpa [𝒜.rk_zeros x.pos.le x.le, spread, pow_sup, sup_assoc, sup_comm (Lin.Sub.pow ..)] using congr($this / q.1).symm

theorem sub_spread (s : ℝ) (A T : Pt → F.Sub Unit) (z) : ball s ⊔ sub (x.V.emb (x.spread (fun z => A z ⊔ T z) z)) =
    ball s ⊔ sub (x.V.emb (x.spread T z)) ⊔ (sub (x.V.emb (A z))).pow _ := by simp [spread, pow_sup, sup_comm (A z), sup_assoc]

theorem on_spread (s : 𝒜.sites ⊆ S) (t : ∀ z, On S (T z)) (z) : On S (x.V.emb (x.spread T z)) :=
  x.V.emb.on (by unfold spread; sites [𝒜.on_zeros x.v z.2 x.ε])

theorem lack_mul (f : 𝓕.Fn A) (s : 𝒜.sites ⊆ S) (g : On S Γ) (t : ∀ z, On S (T z)) (a : ∀ z, On Sᶜ (A z)) :
    x.lack o Γ (fun z => A z ⊔ T z) θ = corank A * x.lack o Γ T θ := by
  refine mul_left_cancel₀ x.pos.ne' ((tendsto_nhds_unique (x.grows ..) (Tendsto.congr (fun q => ?_)
    ((x.grows o Γ T θ).times ((f.tendsto.comp (tendsto_point ..)).const_sub 1)))).trans (mul_left_comm ..))
  have := x.on_spread s t q.2; have := x.V.emb.on g; have := x.V.emb.on (a q.2)
  simp only [sub_spread]; rw [len_sup_pow ..]; simp

theorem lack_le_mul (l : Γ ≤ Δ) (s : 𝒜.sites ⊆ S) (g : On S Δ) (t : ∀ z, On S (T z)) (a : ∀ z, On Sᶜ (A z)) (b : ∀ z, On Sᶜ (B z))
    (h : ∀ᶠ z in generic, exc (A z) (B z) ≤ c) : x.lack o Γ (fun z => B z ⊔ T z) θ ≤ x.lack o Γ (fun z => A z ⊔ T z) θ + c * x.lack o Δ T θ := by
  refine le_of_mul_le_mul_left (((x.grows ..).le ((x.grows o Γ (fun z => A z ⊔ T z) θ).add ((x.grows o Δ T θ).mul c))
    (h.mono fun z h n _ _ => ?_)).trans_eq (by ring)) x.pos
  simp only [sub_spread]
  refine (len_sup_pow_le (S := S) (lat_mono (x.V.emb.mono l)) (by within) (by simpa) (by sites [x.on_spread s t z]) (x.V.emb.on (a z)) (x.V.emb.on (b z))).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by simpa) (len_nonneg ..))

variable (I : Finset α) {A T : α → Pt → F.Sub Unit}

theorem len_le_meet (p : 0 ≤ o) (t : ∀ j, Off 𝒜 (T j)) (Γ z) : len (lat (x.V.emb Γ)) (ball o ⊔ sub (x.V.emb (x.spread (fun z => I.inf (T · z)) z))) ≤
    len (lat (x.V.emb Γ)) (meet o I fun j => x.V.emb (x.spread (T j) z)) +
      x.ε * (o * (1 - rk (I.inf (T · z))) - len (ball 0) (meet o I fun j => x.V.emb (T j z))) := by
  have := JetValueComparison.len_le_meet I (x.V.emb Γ) p (x.V.emb.on (𝒜.on_zeros x.v z.2 x.ε)) fun j => x.V.emb.on (t j z)
  rw [← x.V.emb.rk_eq (I.inf _)]
  simpa [spread, 𝒜.rk_zeros x.pos.le x.le] using this

theorem lack_inf (p : 0 ≤ o) (f : ∀ j, 𝓕.Fn (T j)) (t : ∀ j, Off 𝒜 (T j)) :
    x.lack o Γ (fun z => I.inf (T · z)) θ ≤ ∑ j ∈ I, x.lack o Γ (T j) θ + loss x.O I T o θ := by
  refine le_of_mul_le_mul_left ?_ x.pos
  rw [mul_add, mul_sum]
  exact (x.grows ..).le ((Grows.sum I fun _ => x.grows ..).add ((grows_loss _ I f ..).mul _)) <| .of_forall fun z n _ _ =>
    (x.len_le_meet I (by positivity) t Γ z).trans (add_le_add (len_finsetInf_le _ _ _ fun _ _ => by within) le_rfl)

theorem sum_lack (p : 0 ≤ o) (f : ∀ j, 𝓕.Fn (T j)) (s : 𝒜.sites ⊆ S) (g : On S Γ) (t : ∀ j z, On Sᶜ (T j z)) :
    ∑ j ∈ I, x.lack o Γ (fun z => A j z ⊔ T j z) θ ≤ x.lack o Γ (fun z => I.inf fun j => A j z ⊔ T j z) θ +
      (loss x.O I T o θ + o * (∑ j ∈ I, corank (T j) - corank fun z => I.inf (T · z))) := by
  refine le_of_mul_le_mul_left ?_ x.pos
  rw [mul_add, mul_sum]
  have r {T : Pt → F.Sub Unit} (f : 𝓕.Fn T) := (f.tendsto.comp (tendsto_point x.O θ)).const_sub 1
  refine (Grows.sum I fun _ => x.grows ..).le ((x.grows ..).add (((grows_loss _ I f ..).add (.of_tendsto
    (((tendsto_finsetSum I fun j _ => r (f j)).sub (r (.finsetInf f))).const_mul o))).mul _)) (.of_forall fun z n _ _ => ?_)
  refine (sum_len_le I (by positivity) (x.V.emb.on g) (x.V.emb.on (On.mono (𝒜.on_zeros x.v z.2 x.ε) s)) (fun j => x.V.emb.on (t j z)) fun j => ?_).trans
    (add_le_add (len_mono_right _ (le_meet _ fun j m => ?_)) (le_of_eq ?_))
  · simp only [spread, Hom.map_sup, Lax.map_pow]; gcongr; simp
  · unfold spread; gcongr; exact Finset.inf_le m
  · simp only [corank_emb_zeros, Function.comp, x.V.emb.rk_eq]; ring

theorem lack_chain [Fintype β] {Y : β → F.Sub Unit} {B : β → α → Pt → F.Sub Unit} (p : 0 ≤ o) (q : 0 < c) (d : 0 ≤ δ) (f : ∀ j, 𝓕.Fn (T j))
    (off : ∀ j, Off 𝒜 (T j)) (s : 𝒜.sites ⊆ S) (g : On S Γ) (t : ∀ j z, On S (T j z)) (y : ∀ k, On Sᶜ (Y k)) (b : ∀ k j z, On Sᶜ (B k j z))
    (far : ∀ j ∈ I, δ * c < ∑ k, x.O.short (B k j) (Y k) c θ) : δ * (x.lack o Γ (fun z => I.inf (T · z)) θ - loss x.O I T o θ - #I * c) ≤
      ∑ k, x.lack o (Γ ⊓ (Y k).pow _) (fun z => I.inf fun j => B k j z ⊔ T j z) θ := by
  have h := (((x.grows o Γ (fun z => I.inf (T · z)) θ).sub ((grows_loss x.O I f o θ).mul x.ε)).sub (.level (x.ε * (#I * c)))).mul δ
  refine le_of_mul_le_mul_left (le_of_eq_of_le (by ring) ((le_of_tendsto_of_tendsto h (Grows.sum univ fun _ => x.grows ..) ?_).trans_eq (mul_sum ..).symm)) x.pos
  filter_upwards [eventually_level x.O θ, I.eventually_all.2 fun j m => Tendsto.eventually_const_lt (far j m) (Grows.sum univ fun _ => JetValueComparison.grows ..)]
  rintro ⟨n, z⟩ ⟨l, -⟩ far
  refine div_le_div_of_nonneg_right ?_ l.le
  have h := chain_le I (s := o * n) (Z := x.V.emb (𝒜.zeros x.v z.2 x.ε)) (mul_pos q l) d (fun j => x.on_spread s (t j) z) (fun k => x.V.emb.on (y k))
    (fun k j => x.V.emb.on (b k j z)) (fun j m => by
      simpa only [excMod, sup_comm, ← sum_div, mul_comm c, ← div_div, le_div_iff₀ q] using (far j m).le)
    (fun j => x.V.emb.mono le_sup_left) (lies_lat.2 (x.V.emb.on g)) (lat_le_ball _)
  rw [corank_emb_zeros] at h
  refine le_trans (mul_le_mul_of_nonneg_left ?_ d) (h.trans (sum_le_sum fun k _ => ?_))
  · linarith [x.len_le_meet I (o := o * n) (by positivity) off Γ z]
  rw [lat_smul_lat (by sites [x.V.emb.on g, x.V.emb.on (y k)])]
  refine len_mono (by simp) (le_meet _ fun j m => ?_)
  simp only [spread]; grw [Finset.inf_le m]; simp [pow_sup, sup_comm (B k j z), sup_assoc]

end Stage
end RankTwoForms.Leaf.JetValueComparison
