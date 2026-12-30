import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Decomposition.SumsOfImages

noncomputable section
namespace RankTwoForms.Leaf.Near
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter
variable {K : Lin} [Tensor K] [ValuedField K] {P P' : Type} {X : Samp K P} {q θ Θ c : ℝ} {L M Y Z W G : K.Mod Unit} {Γ : P → K.Mod Unit}
  {N E : K.Sub Unit} {A B : P → K.Sub Unit} {e : P → ℝ}

theorem Image.exists_lies (h : Image X q L Γ) : ∃ Γ', Image X q L Γ' ∧ (∀ z, Γ' z ≤ L ⊓ Γ z) ∧ ∀ᶠ S in Site.large, ∀ z, Lies S (Γ' z) := by
  induction h with
  | @copy S N E A _ x n a e =>
    obtain ⟨U, u, k, o⟩ := exists_common_sites (N ⊓ E) A
    exact ⟨_, (copy x n a e).mono fun _ => le_rfl, fun _ => le_rfl, (Site.eventually_subset u).mono fun V v z => by sites⟩
  | act a _ l ih =>
    obtain ⟨Γ, h, i, o⟩ := ih
    refine ⟨fun z => a.act (Γ z), h.act a fun z => act_mono a inf_le_right, fun z => le_inf ?_ ((act_mono a (i z)).trans (l z)), ?_⟩
    · exact act_mono a ((i z).trans inf_le_left)
    · filter_upwards [o, eventually_on a.graph] with S o g z using Lies.act (o z) g
  | sup _ _ a b =>
    obtain ⟨⟨Γ, h, i, o⟩, Γ', h', i', o'⟩ := And.intro a b
    refine ⟨Γ ⊔ Γ', (h.mono fun _ => inf_le_right.trans le_sup_left).sup (h'.mono fun _ => inf_le_right.trans le_sup_right),
      fun z => sup_le ((i z).trans (by gcongr; simp)) ((i' z).trans (by gcongr; simp)), ?_⟩
    filter_upwards [o, o'] with S o o' z using Class.sup _ (o z) (o' z)

def Covers (X : Samp K P) (Θ q : ℝ) (M : K.Mod Unit) (B : P → K.Sub Unit) (e : P → ℝ) : Prop :=
  ∃ L Γ Z, Image X q L Γ ∧ L ⊔ Z = M ∧ ∀ z, len (Z ⊔ L ⊓ Γ z) (twist Θ M ⊔ sub (B z)) ≤ Θ * e z

theorem len_sup_inf_sub (y : Y ≤ sub N) (w : W ≤ sub N) (a) : len Y (W ⊔ sub (N ⊓ a)) = len Y (W ⊔ sub a) := by
  rw [inf_comm, Hom.map_inf, ← sup_inf_assoc_of_le _ w, len_inf_of_le y]

theorem len_sup_le_add_kernel {D : K.Mod Unit} (y : Y ≤ L) (w : W ≤ L) (d : W ≤ D) (v : L ≲ W) (u : Z ≲ D) :
    len (Y ⊔ Z) D ≤ len Y (W ⊔ G) + len (Z ⊔ L ⊓ G) D := by
  refine (len_mono_left (sup_le_sup_left (le_sup_left (b := L ⊓ G)) Y) D).trans ?_
  rw [len_sup_eq _ _ _ (by within), ← len_inf_of_le (Z := W ⊔ G) y, sup_inf_assoc_of_le _ w, inf_comm G]
  gcongr len _ ?_ + _; order

namespace Covers
variable (h : Covers X Θ q M B e)
include h

theorem nonneg : 0 ≤ q := let ⟨_, _, _, i, _⟩ := h; i.nonneg

protected theorem move (g) : Covers X Θ q (move g M) (fun z => perm g (B z)) e := by
  obtain ⟨L, Γ, Z, i, rfl, k⟩ := h
  exact ⟨_, _, move g Z, i.move g, by simp, fun z => by simpa using (len_move g ..).trans_le (k z)⟩

protected theorem comp (f : P' → P) : Covers (X.comp f) Θ q M (fun z => B (f z)) fun z => e (f z) :=
  let ⟨_, _, Z, i, m, k⟩ := h; ⟨_, _, Z, i.comp f, m, fun _ => k _⟩

theorem act (a : K.Map Unit Unit) (l : ∀ z, a.image (span M ⊓ B z) ≤ A z) : Covers X Θ q (a.act M) A e := by
  obtain ⟨L, Γ, Z, i, m, k⟩ := h
  refine ⟨_, _, a.act Z, i.act a fun _ => le_rfl, by rw [← m, act_sup], fun z => le_trans ?_ (k z)⟩
  have u : Z ⊔ L ⊓ Γ z ≤ M := by order
  rw [inf_of_le_right (act_mono a inf_le_left), ← act_sup, ← len_sup_inf_sub (u.trans (le_sub_span M)) (by simp [le_sub_span]) (B z)]
  exact len_act_le_of a le_top (by grw [top_inf_eq, act_sup, act_twist, act_sub, l z]) (by within)

theorem congr (l : ∀ z, span M ⊓ B z ≤ A z) : Covers X Θ q M A e := by simpa using h.act (A := A) 1 (by simpa using l)

protected theorem mul [HasLim B] : ∀ᶠ S in Site.large, ∀ (T N E) (A : P → K.Sub Unit) [HasLim A], On (T \ S) N → (∀ z, On (T \ S) (A z)) → On (S ∪ T)ᶜ E →
    Covers (X * sampledSystem₂ N A) Θ (q * rk E) (M ⊓ sub (N ⊓ E)) (fun z => B z ⊔ A z) fun z => e z * exc (N ⊓ E) (A z) := by
  obtain ⟨L, Γ₀, Z, i, m, k⟩ := h
  obtain ⟨Γ, i, l, o⟩ := i.exists_lies
  obtain ⟨U, u, -, b⟩ := exists_common_sites ⊤ B
  filter_upwards [i.mul, o, eventually_lies L, eventually_lies Z, eventually_lies M, Site.eventually_subset u] with S i o _ _ _ _ T N E A _ n a f
  refine ⟨_, _, Z ⊓ sub (N ⊓ E), i T N E A n a f, by rw [← m, ← mul_lat (I := L ⊔ Z), sup_mul_eq, mul_lat, mul_lat], fun z => ?_⟩
  have d : On Sᶜ (N ⊓ E) := by sites
  clear i n f; generalize N ⊓ E = D at *
  have v : Z ⊔ L ⊓ Γ₀ z ≤ M := by order
  have v' : Z ⊔ Γ z ≤ Z ⊔ L ⊓ Γ₀ z := sup_le_sup_left (l z) _
  clear m
  have := len_smul_target_right (S := S) (A := B z) (A' := A z) (by sites) (by sites) (lat D) (Z ⊔ Γ z) (twist Θ M) (by within) (by within [v'.trans v])
  rw [lat_smul, lat_smul] at this
  simp only [pow_unit, span_lat] at this
  grw [← mul_assoc, ← k z, ← len_mono_left v' _ (by within), mul_comm, ← this, ← len_sup_of_le (Y := _ ⊓ sub D) (W := sub (A z)) (by simp [le_sup_of_le_right])]
  · simp only [Hom.map_inf (twist Θ), twist_sub]
    refine len_mono_left ?_ _ (.sup ⟨Θ, by grw [v', v]; simp⟩ (.of_le (le_sup_of_le_right (sub.mono le_sup_right))))
    rw [← mul_lat (I := Z ⊔ Γ z), sup_mul_eq, mul_lat, mul_lat, sup_assoc]; grw [inf_le_right (a := L ⊓ sub D), inf_le_right (a := L)]
  all_goals exact exc_nonneg ..

variable (b : M ≲ ball 0)
include b

theorem shallow (p : 0 ≤ θ) (l : θ ≤ Θ) (t : 0 < Θ) : Covers X θ q M B e := by
  obtain ⟨L, Γ, Z, i, m, k⟩ := h
  refine ⟨L, Γ, Z, i, m, fun z => le_of_mul_le_mul_left ?_ t⟩
  grw [Tube.len_values_le (B z) (by order) p l b, k z, mul_left_comm]

theorem lift [HasLim A] (t : 0 < Θ) (x : sampledSystem₂ N A = X) (y : Y ≤ lat N) : ∃ Y' Z, Y' ⊔ Z ≤ M ∧ rk (span Y') ≤ q * rk (span Y) ∧ ∀ θ ∈ Set.Icc 0 Θ,
    len M (Y' ⊔ Z ⊔ twist θ M) ≤ q * len (lat N) (Y ⊔ twist θ (lat N)) ∧ ∀ z,
      len (Y' ⊔ Z) (twist θ M ⊔ sub (B z)) ≤ q * len Y (twist θ (lat N) ⊔ sub (A z)) + θ * e z ∧
      len M (Y' ⊔ twist θ M ⊔ sub (B z)) ≤ q * len (lat N) (Y ⊔ twist θ (lat N) ⊔ sub (A z)) + θ * e z := by
  obtain ⟨L, Γ, Z, i, m, k⟩ := h
  obtain ⟨S, s, o, n⟩ := Site.exists_large ((eventually_lies Y).and (eventually_lies (lat N)))
  obtain ⟨f, c⟩ := i.carries x s
  have l : L ≤ M := by order
  have l' : Z ≤ M := by order
  have y' := c.le y
  refine ⟨f Y, Z, by order, c.rank o, fun θ ⟨p, u⟩ => ⟨?_, fun z => ?_⟩⟩
  · have := c.len_le θ none p le_rfl y n o
    simp only [Option.elim, sup_bot_eq, c.top] at this
    nth_rw 1 [← m]
    rw [len_sup_of_le (by order)]; refine le_trans ?_ this; gcongr; simp
  replace k : len (Z ⊔ L ⊓ Γ z) (twist θ M ⊔ sub (B z)) ≤ θ * e z :=
    le_of_mul_le_mul_left (by grw [Tube.len_values_le (B z) (by order) p u b, k z, mul_left_comm]) t
  have a := c.len_le θ (some z) p y bot_le o (Class.bot _)
  have a' := c.len_le θ (some z) p le_rfl y n o
  simp only [Option.elim, c.bot, bot_sup_eq, c.top] at a a'
  have d := (twist θ).mono l
  grw [← a, ← a', ← k]
  refine ⟨len_sup_le_add_kernel y' (twist_le _ p) (by order) (by within) (by within), ?_⟩
  nth_rw 1 [← m]
  exact (len_sup_le_add_kernel (G := Γ z) le_rfl (sup_le y' (twist_le _ p)) (by order) (by within) (by within)).trans
    (add_le_add le_rfl (len_mono_right _ (by order) (by within)))

theorem hullAt_le (w : Weight P) (d : Bdd e) (t : 0 < Θ) (p : 0 ≤ c) : w.hullAt Θ c M B ≤ q * X.hullAt w Θ c + c * w e := by
  obtain ⟨J, j : w.IsLenMinimiser .., -⟩ := w.exists_isLenMinimiser c (lat X.source) (vanish (lat X.source) X.kernel fun _ => Θ)
  obtain ⟨Y, Z, l, -, k⟩ := h.lift b t X.sampled_source_kernel j.le
  obtain ⟨a, k⟩ := k Θ ⟨t.le, le_rfl⟩
  generalize Y ⊔ Z = W at *
  have : w.lenShare (vanish M B fun _ => Θ) (W ⊔ twist Θ M) ≤ w fun z => q * len J (vanish (lat X.source) X.kernel (fun _ => Θ) z) + Θ * e z :=
    w.mono (fun z => (len_sup_of_le le_sup_left).trans_le (k z).1) (bdd_len _ _) (.add (.mul (.const _) (bdd_len _ _ (by within_all [j.le]))) (by fun_prop))
  have := h.nonneg
  rw [Weight.hullAt, div_le_iff₀ t]
  grw [w.lenHull_le (J := W ⊔ twist Θ M) c _ (sup_le l (twist_le _ t.le)) (by within) (by within_all), a, ‹w.lenShare _ _ ≤ _›,
    len_mono_right _ le_sup_left j.within, Samp.hullAt, Weight.hullAt, ← j.eq]
  simp only [w.map_add, w.const_mul, Weight.lenShare]; apply le_of_eq; field_simp; ring

theorem le_hullAt (w : Weight P) (d : Bdd e) (t : 0 < Θ) (p : 0 ≤ c) :
    c * w.share B (span M) - w.hullAt Θ c M B ≤ q * (c * w X.rank - X.hullAt w Θ c) + c * w e := by
  obtain ⟨L, Γ, Z, i, m, k⟩ := h
  have l : L ≤ M := by order
  have l' : Z ≤ M := by order
  have : w.lengthDeficit c M (vanish M B fun _ => Θ) ≤ q * (Θ * (c * w X.rank - X.hullAt w Θ c)) + c * (Θ * w e) := by
    refine w.lengthDeficit_le (fun J j v => ?_) (by within_all)
    have u := i.deficit w t p (le_sup_of_le_right (a := J) ((twist Θ).mono l))
    have : w.lenShare (fun z => vanish M B (fun _ => Θ) z ⊔ J) M ≤ w fun z => len L (J ⊔ twist Θ M ⊔ L ⊓ Γ z) + Θ * e z := by
      refine w.mono (fun z => ?_) (bdd_len _ _) ((bdd_len _ _).add (by fun_prop))
      refine (Tube.len_le_add_of (Z ⊔ L ⊓ Γ z) (by within) (by within)).trans (add_le_add ?_ ((len_mono_right _ le_sup_left (by within)).trans (k z)))
      nth_rw 1 [← m]
      rw [len_sup_of_le (by order)]; unfold vanish; exact len_mono_right _ (by order) (by within)
    grw [this, w.map_add, w.const_mul]
    linarith [len_mono l (le_sup_left (b := twist Θ M)) v]
  simp only [Weight.lengthDeficit, Weight.lenShare, vanish, Tube.len_twist_values M _ t.le b, w.const_mul] at this
  refine le_of_mul_le_mul_right ?_ t
  rw [sub_mul, Weight.hullAt, div_mul_cancel₀ _ t.ne', Weight.share]; linarith

end Covers
end RankTwoForms.Leaf.Near
