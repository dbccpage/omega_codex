import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Operators
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Product
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.SampledSystems
import Gln.GaussianModel.RankTwo.Foundations.Cuts.LatticeCuts
import Gln.GaussianModel.RankTwo.Leaf.Tube.ValueLengths
import Gln.GaussianModel.MaassForms.AnchoredMultipliers.Sheaves.Subsystems

noncomputable section
namespace RankTwoForms.Leaf.Near
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter
variable {K : Lin} [Tensor K] [ValuedField K] {P P' : Type} {X : Samp K P} {q θ c : ℝ} {L Y Z : K.Mod Unit} {Γ Γ' : P → K.Mod Unit} {N E : K.Sub Unit}
  {A : P → K.Sub Unit} {S : Set Site}

inductive Image (X : Samp K P) : ℝ → K.Mod Unit → (P → K.Mod Unit) → Prop
  | copy {S : Set Site} {N E : K.Sub Unit} {A : P → K.Sub Unit} [HasLim A] : sampledSystem₂ N A = X → On S N → (∀ z, On S (A z)) → On Sᶜ E →
    Image X (rk E) (lat (N ⊓ E)) fun z => sub (A z)
  | act {q : ℝ} {L : K.Mod Unit} {Γ Γ' : P → K.Mod Unit} (a : K.Map Unit Unit) : Image X q L Γ → (∀ z, a.act (L ⊓ Γ z) ≤ Γ' z) → Image X q (a.act L) Γ'
  | sup {q q' : ℝ} {L L' : K.Mod Unit} {Γ : P → K.Mod Unit} : Image X q L Γ → Image X q' L' Γ → Image X (q + q') (L ⊔ L') Γ

theorem len_mul_lat_le {W : K.Mod Unit} (e : On Sᶜ E) (l : Z ⊓ sub E ≤ W) (y : Lies S Y := by sites) (z : Lies S Z := by sites) (w : Y ≲ Z := by within) :
    len (Y ⊓ sub E) W ≤ rk E * len Y Z := by
  rw [← len_inf_apart (M := E) (Y := Y) (R := Z), ← len_inf_of_le (Z := Z) (W := sub E) inf_le_right]
  exact len_mono_right _ l

theorem len_act_le_of {W : K.Mod Unit} (a : K.Map Unit Unit) (i : Y ≤ L) (l : a.act (L ⊓ Z) ≤ W) (w : Y ≲ Z := by within) : len (a.act Y) W ≤ len Y Z := by
  rw [← len_inf_of_le (Z := Z) i, inf_comm]
  exact (len_mono_right _ l (.act (by within) a)).trans (len_act_le a _ _)

theorem image_le_of_indep {a : K.Map Unit Unit} (h : Indep a.graph E := by sites) : a.image E ≤ E := by
  have := Anchored.preimage_pow h
  rw [pow_unit] at this; rw [Lin.Map.image_le_iff, this]; exact le_sup_right

theorem act_inf_sub {a : K.Map Unit Unit} (h : Indep a.graph E := by sites) (k : Apart (sub E) L := by sites) : a.act (L ⊓ sub E) = a.act L ⊓ sub E := by
  have := smul_relImage (I := lat E) (Y := L) (R := a.graph)
  rw [lat_smul, lat_smul] at this
  simp only [← act_eq_relImage, pow_unit, span_lat] at this
  rw [this, left_eq_inf]; grw [inf_le_right, act_sub, image_le_of_indep h]

structure Carries (S : Set Site) (q : ℝ) (M L : K.Mod Unit) (B Γ : P → K.Mod Unit) (h : K.Mod Unit → K.Mod Unit) : Prop where
  top : h M = L
  le {Y : K.Mod Unit} : Y ≤ M → h Y ≤ L
  rank {Y : K.Mod Unit} : Lies S Y → rk (span (h Y)) ≤ q * rk (span Y)
  len_le {Y Z : K.Mod Unit} (θ : ℝ) (z : Option P) : 0 ≤ θ → Y ≤ M → Z ≤ M → Lies S Y → Lies S Z →
    len (h Y) (h Z ⊔ twist θ L ⊔ z.elim ⊥ Γ) ≤ q * len Y (Z ⊔ twist θ M ⊔ z.elim ⊥ B)

theorem Carries.bot {M h} (c : Carries S q M L Γ' Γ h) : h ⊥ = ⊥ :=
  span_eq_bot.1 (eq_of_le_of_rk_le bot_le (by simpa using c.rank (Class.bot _))).symm

namespace Image
variable (h : Image X q L Γ)
include h

theorem mono (l : ∀ z, L ⊓ Γ z ≤ Γ' z) : Image X q L Γ' := by simpa using h.act 1 (Γ' := Γ') (by simpa using l)

theorem nonneg : 0 ≤ q := by induction h <;> first | exact rk_nonneg _ | linarith

protected theorem twist (t : ℝ) : Image X q (twist t L) fun z => twist t (Γ z) := by
  simpa using h.act (scalarMap t) (Γ' := fun z => twist t (Γ z)) (by simp)

protected theorem move (g) : Image X q (move g L) fun z => move g (Γ z) := by
  induction h with
  | @copy S N E A _ x n a e =>
    rw [← (perm g).rk_eq E]
    simpa only [move_lat, move_sub, Hom.map_inf] using copy ((sampled_perm g N A).trans x) (On.image n g) (fun z => On.image (a z) g) (Set.image_compl_eq g.bijective ▸ On.image e g)
  | act a _ l ih => rw [move_act]; exact ih.act _ fun z => by rw [← Hom.map_inf, ← move_act]; exact (move g).mono (l z)
  | sup _ _ a b => simpa using a.sup b

protected theorem comp (f : P' → P) : Image (X.comp f) q L fun z => Γ (f z) := by
  induction h with
  | @copy S N E A _ x n a e => have := HasLim.comp A f; exact copy (A := fun z => A (f z)) (by simp [← x]) n (fun _ => a _) e
  | act a _ l ih => exact ih.act a fun _ => l _
  | sup _ _ a b => exact a.sup b

protected theorem mul : ∀ᶠ S in Site.large, ∀ (T M E) (B : P → K.Sub Unit) [HasLim B], On (T \ S) M → (∀ z, On (T \ S) (B z)) → On (S ∪ T)ᶜ E →
    Image (X * sampledSystem₂ M B) (q * rk E) (L ⊓ sub (M ⊓ E)) fun z => L ⊓ Γ z ⊓ sub (M ⊓ E) ⊔ sub (B z) := by
  induction h with
  | @copy S N E A _ x n a e =>
    obtain ⟨U, u, n', a'⟩ := exists_common_sites N A
    filter_upwards [Site.eventually_subset u, eventually_on E] with V v e' T M F B _ m b f
    have := copy (X := X * sampledSystem₂ M B) (S := S ∩ U ∪ T \ V) (N := N ⊓ M) (E := E ⊓ F) (A := fun z => A z ⊔ B z)
      (by rw [← x, sampledSystem_mul n' a' (by sites) (by sites)]) (by sites) (by sites) (by sites)
    rw [Indep.rk_inf (by sites), inf_inf_inf_comm, ← lat_inf_sub] at this
    refine this.mono fun z => ?_
    have d : lat (N ⊓ E ⊓ A z ⊔ M ⊓ F ⊓ B z) = _ := lat_sup (red.map_sup_of_indep (by sites))
    rw [lat_inf_sub, lat_inf_sub, ← inf_inf_sup (S := V) (by sites) (by sites) (by sites) (by sites), inf_comm, ← lat_inf_sub, d]
    grw [inf_le_right (a := N ⊓ E) (b := M ⊓ F), sup_comm, sup_inf_assoc_of_le _ (lat_le_sub_iff.2 inf_le_left), sup_comm, lat_inf_sub (N ⊓ E)]
    gcongr; simp
  | @act q L Γ Γ' a _ l ih =>
    filter_upwards [ih, eventually_on a.graph, eventually_lies L] with S ih g o T M E B _ m b e
    rw [← act_inf_sub]
    refine (ih T M E B m b e).act a fun z => ?_
    grw [inf_le_right (a := L ⊓ _), act_sup, act_sub]
    refine sup_le_sup (le_inf (le_inf ?_ ?_) ?_) (sub.mono image_le_of_indep)
    · grw [inf_le_left, inf_le_left]
    · grw [inf_le_left, l z]
    · grw [inf_le_right (a := L ⊓ _), act_sub, image_le_of_indep]
  | @sup q q' L L' Γ _ _ a b =>
    filter_upwards [a, b, eventually_lies L, eventually_lies L'] with S a a' o o' T M E B _ m b e
    rw [add_mul, ← mul_lat, sup_mul_eq, mul_lat, mul_lat]
    exact ((a T M E B m b e).mono fun z => inf_le_right.trans (by gcongr; simp)).sup ((a' T M E B m b e).mono fun z => inf_le_right.trans (by gcongr; simp))

theorem carries [HasLim A] (x : sampledSystem₂ N A = X) (s : S.Countable) : ∃ f, Carries S q (lat N) L (fun z => sub (A z)) Γ f := by
  induction h with
  | @copy T M E B _ y m b e =>
    obtain ⟨U, u, m', b'⟩ := exists_common_sites M B
    obtain ⟨g, n, k⟩ := sample_eq_iff.1 (x.trans y.symm)
    obtain ⟨V, i, v, e⟩ := On.exists_countable e
    obtain ⟨j, f, d⟩ := exists_perm_disjoint (u.mono (Set.inter_subset_right (s := T))) (s.image g) v (by sites)
    have n' : perm (j * g) N = M := by rw [perm_mul, n, On.fixed (On.inter m m') f]
    have k' (z) : M ⊓ perm (j * g) (A z) = M ⊓ B z := by
      rw [← n', ← Hom.map_inf, perm_mul _ _ (N ⊓ _), k, n', On.fixed (by sites) f]
    have o {Y : K.Mod Unit} (y : Lies S Y) : Lies Vᶜ (move (j * g) Y) := move_mul j g Y ▸ Lies.compl (Lies.image (Lies.image y g) j) d
    clear n k f
    generalize j * g = g at *
    refine ⟨fun Y => move g Y ⊓ sub E, by simp [n', lat_inf_sub], fun y => ?_, fun y => ?_, fun {Y Z} θ z _ y y' l l' => ?_⟩
    · grw [y, move_lat, n', lat_inf_sub]
    · have := o y
      rw [Hom.map_inf, span_sub, Indep.rk_inf (by sites), mul_comm]; simp
    · replace l := o l; replace l' := o l'
      replace y := (move g).mono y; replace y' := (move g).mono y'
      have t : len Y (Z ⊔ twist θ (lat N) ⊔ z.elim ⊥ fun z => sub (A z)) = len (move g Y) (move g Z ⊔ twist θ (lat M) ⊔ z.elim ⊥ fun z => sub (B z)) := by
        simp only [move_lat, n'] at y y'
        rw [← len_move g]
        cases z <;> simp only [Option.elim, Hom.map_sup, move_twist, move_lat, move_sub, n', sup_bot_eq]
        have p : move g Z ⊔ twist θ (lat M) ≤ sub M := sup_le (y'.trans (by simp)) (by simp)
        rw [← len_inf_of_le (y.trans (lat_le_sub M)), sup_inf_assoc_of_le _ p, ← Hom.map_inf, inf_comm, k', inf_comm, Hom.map_inf,
          ← sup_inf_assoc_of_le _ p, len_inf_of_le (y.trans (lat_le_sub M))]
      simp only [move_lat, n'] at y
      rw [t]
      refine len_mul_lat_le (S := Vᶜ) (by sites) ?_ l (by cases z <;> dsimp only [Option.elim] <;> sites)
      have : Lies Vᶜ (z.elim ⊥ fun z => sub (B z)) := by cases z <;> dsimp only [Option.elim] <;> sites
      rw [← mul_lat, sup_mul_eq, sup_mul_eq, twist_mul, lat_mul_lat, mul_lat, mul_lat]
      exact sup_le_sup_left inf_le_left _
  | @act q L Γ Γ' a _ l ih =>
    obtain ⟨f, c⟩ := ih
    refine ⟨fun Y => a.act (f Y), by rw [c.top], fun y => by gcongr; exact c.le y, fun o => ?_, fun θ z p y y' o o' => le_trans ?_ (c.len_le θ z p y y' o o')⟩
    · rw [span_act]; exact (a.rk_image_le _).trans (c.rank o)
    · have := c.le y
      refine len_act_le_of a this ?_
      rw [inf_comm, sup_inf_assoc_of_le _ (sup_le (c.le y') (twist_le _ p)), act_sup, act_sup, act_twist, inf_comm]
      gcongr; cases z <;> simp [l]
  | @sup q q' L L' Γ _ _ a b =>
    obtain ⟨⟨f, c⟩, f', c'⟩ := And.intro a b
    refine ⟨fun Y => f Y ⊔ f' Y, by rw [c.top, c'.top], fun y => sup_le_sup (c.le y) (c'.le y), fun o => ?_, fun θ z p y y' o o' => ?_⟩
    · grw [Hom.map_sup, rk_sup_le, c.rank o, c'.rank o, add_mul]
    · have := c.le y; have := c'.le y
      grw [add_mul, ← c.len_le θ z p y y' o o', ← c'.len_le θ z p y y' o o']
      refine (len_sup_le _ _ _ (by within)).trans ?_
      gcongr <;> simp

theorem deficit (w : Weight P) (t : 0 < θ) (p : 0 ≤ c) {J : K.Mod Unit} (j : twist θ L ≤ J) :
    c * (w fun z => len L (J ⊔ L ⊓ Γ z)) ≤ len L J + q * (θ * (c * w X.rank - X.hullAt w θ c)) := by
  induction h generalizing J with
  | @copy S N E A _ x n a e =>
    have u := w.hullAt_smul a θ c (lat E) (lat N)
    rw [← mul_eq_smul, mul_comm, lat_mul_lat, span_lat, Weight.hullAt, div_eq_iff t.ne', ← Samp.hullAt_sampled, x] at u
    have r (z) : len (lat (N ⊓ E)) (twist θ (lat (N ⊓ E)) ⊔ sub (A z)) = θ * (X.rank z * rk E) := by
      have := excess_inf_sup_of_on_compl₂ n (a z) e (Class.bot _)
      rw [sup_bot_eq, excess_bot₂] at this
      rw [Tube.len_twist_values _ _ t.le, span_lat, this, ← x, Samp.rank_sampledSystem]
    generalize lat (N ⊓ E) = L at *
    have k := w.mul_lenShare_quot_le c L (L ⊓ J) (vanish L A fun _ => θ)
    simp only [Weight.lengthDeficit, u, Weight.lenShare, vanish, r, Weight.const_mul, Weight.mul_const, len_inf L J] at k
    refine le_trans (mul_le_mul_of_nonneg_left (w.mono (fun z => ?_) (bdd_len _ _) (bdd_len _ _)) p) (k.trans_eq (by ring))
    rw [sup_right_comm, ← len_inf' L (_ ⊔ sub _), sup_inf_assoc_of_le _ (sup_le (twist_le _ t.le) inf_le_left), inf_comm (sub _)]
    exact len_mono_right _ (sup_le_sup_right (sup_le j inf_le_right) _) (by within)
  | @act q L Γ Γ' a _ l ih =>
    have i : twist θ L ≤ a.submodulePreimage J := act_le_iff.1 (by simpa)
    have e : len (a.act L) J = len L (a.submodulePreimage J) := by
      rw [← len_inf_of_le (act_mono a le_top), inf_comm, ← act_inf_preact, top_inf_eq, len_act_act a L (a.submodulePreimage J), sup_of_le_left]
      exact (le_sup_right.trans (preact_act a ⊥).ge).trans (by gcongr; simp)
    refine le_trans (mul_le_mul_of_nonneg_left (w.mono (fun z => len_act_le_of a le_rfl ?_ (by within)) (bdd_len _ _) (bdd_len _ _)) p) (e ▸ ih i)
    grw [inf_le_right, act_sup]
    exact sup_le_sup (act_le_iff.2 le_rfl) (le_inf (act_mono a inf_le_left) (l z))
  | @sup q q' L L' Γ _ _ a b =>
    rw [Hom.map_sup, sup_le_iff] at j; obtain ⟨i, j⟩ := j
    have : (w fun z => len (L ⊔ L') (J ⊔ (L ⊔ L') ⊓ Γ z)) ≤ w fun z => len L (L' ⊔ J ⊔ L ⊓ Γ z) + len L' (J ⊔ L' ⊓ Γ z) :=
      w.mono (fun z => by rw [len_sup_eq _ _ _ (by within), sup_assoc]; gcongr <;> simp) (bdd_len _ _) ((bdd_len _ _).add (bdd_len _ _))
    grw [this, w.map_add, len_sup_eq L L' J]
    linarith [a (le_sup_of_le_right (a := L') i), b j]

end Image
end RankTwoForms.Leaf.Near
