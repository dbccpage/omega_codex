import Gln.GaussianModel.RankTwo.SecondReduction.Series.Sheaves.TwistedExactFamilies
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Sheaves.LimitsOfConstants

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations hiding red
open GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField

variable {ι κ : Type} [Finite ι] [Finite κ] {θ : ℝ}

section
variable {K : Lin} [Tensor K] [ValuedField K] {Y Z : K.Mod ι}

theorem edist_sup_ball (y : Y ≤ ball 0) (z : Z ≤ ball 0) (θ : ℝ) :
    edist (Y ⊔ ball θ) (Z ⊔ ball θ) = .ofReal (len Y (Z ⊔ ball θ) + len Z (Y ⊔ ball θ)) := by
  rw [edist_eq_len (by within) (by within), len_sup_of_le le_sup_right, len_sup_of_le le_sup_right]

theorem continuous_lat_sup_ball (p : 0 < θ) : Continuous fun X : K.Sub ι => lat X ⊔ ball θ := by
  refine LipschitzWith.continuous (K := θ.toNNReal) fun X Y => ?_
  grw [edist_sup_ball (lat_le_ball _) (lat_le_ball _), len_lat_sup_ball (lat_le_ball _) _ p.le, len_lat_sup_ball (lat_le_ball _) _ p.le, ← mul_excMod _ _,
    ← mul_excMod _ _, ← mul_add, ← distMod, distMod_le_dist _ _, ENNReal.ofReal_mul p.le, edist_dist]; rfl

theorem tendsto_sup_ball_of_le {Y : ℝ → K.Mod ι} (y : ∀ k, Y k ≤ ball 0) (z : Z ≤ ball 0)
    (h : Tendsto (fun k => len (Y k) (Z ⊔ ball θ) + len Z (Y k ⊔ ball θ)) atTop (𝓝 0)) : Tendsto (fun k => Y k ⊔ ball θ) atTop (𝓝 (Z ⊔ ball θ)) :=
  tendsto_iff_edist_tendsto_0.2 (by simpa [edist_sup_ball (y _) z] using ENNReal.tendsto_ofReal h)

theorem tendsto_inf_comap (l : Y ≤ ball 0) (Z : K.Mod κ) (f : Mat ι κ) (θ : ℝ) :
    Tendsto (fun k => Y ⊓ (Z ⊔ ball k).comap f ⊔ ball θ) atTop (𝓝 (Y ⊓ Z.comap f ⊔ ball θ)) := by
  refine tendsto_sup_ball_of_le (fun _ => inf_le_of_left_le l) (inf_le_of_left_le l) ?_
  have w : Y.map f ≲ (Y ⊓ ball θ).map f := Within.map (by within) f
  have t := (tendsto_len_sup_ball (Y.map f) ((Y ⊓ ball θ).map f ⊔ Z) (w.trans_le le_sup_left)).const_sub (len (Y.map f) ((Y ⊓ ball θ).map f ⊔ Z))
  have e (Z : K.Mod κ) : len (Y.map f) ((Y ⊓ ball θ).map f ⊔ Z) = len Y (Y ⊓ Z.comap f ⊔ ball θ) := by
    have k (X : K.Mod ι) : (X.map f ⊔ Z).comap f = X ⊔ Z.comap f := by ext; simp [Lin.Sub.mem_sup, ← eq_sub_iff_add_eq']
    rw [len_map _ _ _ (w.trans_le le_sup_left), k]
    refine len_congr_right ?_
    rw [inf_comm Y (_ ⊔ _), inf_comm Y (_ ⊔ _), sup_inf_assoc_of_le _ inf_le_left, sup_inf_assoc_of_le _ inf_le_left]; ac_rfl
  refine (sub_self (_ : ℝ) ▸ t).congr fun k => ?_
  have m : Y ⊓ Z.comap f ≤ Y ⊓ (Z ⊔ ball k).comap f := by gcongr; simp
  rw [sup_assoc, e, e, len_eq_of_le_left (inf_le_left (b := (Z ⊔ ball k).comap f)) _ l.within_sup, ← sup_assoc, sup_eq_left.2 m,
    len_of_le (le_sup_of_le_left m)]; ring

theorem tendsto_saturate (Y : K.Mod ι) (p : 0 ≤ θ) : Tendsto (fun k => twist (-k) Y ⊓ ball 0 ⊔ ball θ) atTop (𝓝 (lat (span Y) ⊔ ball θ)) := by
  refine tendsto_sup_ball_of_le (fun _ => inf_le_right) (lat_le_ball _) (squeeze_zero (fun _ => add_nonneg (len_nonneg ..) (len_nonneg ..)) (fun k => ?_)
    (by simpa using ((tendsto_lead_atTop Y).const_sub (rk (span Y))).const_mul θ))
  have l : twist (-k) Y ⊓ ball 0 ≤ lat (span Y) := inf_le_inf_right _ (twist_le_sub.2 (le_sub_span Y))
  have a := len_eq_of_le_left l (ball θ); have b := mul_rk_lead_le (twist (-k) Y) p
  rw [len_lat_ball _ p] at a; rw [lead_twist, sub_zero, zero_sub, neg_neg] at b; rw [len_of_le (le_sup_of_le_left l)]; linarith

end

namespace HugePrime
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] {W : AllFields τ L}
  (Φ : HugePrime Q W) {u : Posn}

theorem modOver_associatedSubfield_twist (t) {Y : Φ.Star.Mod ι} (y : ModOver (Maass.old Φ.consts) Y) : ModOver (Maass.old Φ.consts) (twist t Y) :=
  twist_eq_relImage t Y ▸ Class.relImage _ (ModOver.sub <| exchangeable_of_dist_turn_perm_lt fun g _ e =>
    ⟨relOfMat 1, Class.relOfMat _, by convert e; rw [perm_scalarRel, dist_eq_zero]; ext; simp [mem_turn, mem_iff_rel (R := relOfMat 1), ← funext_iff,
      show ∀ x y : ι ⊕ ι → Φ.Star.M, ((fun i (_ : Unit) => x i) = fun i _ => y i) ↔ x = y by simp [funext_iff]]⟩) y

theorem modOver_associatedSubfield_ball (t) : ModOver (Maass.old Φ.consts) (ball t : Φ.Star.Mod ι) := by simpa using Φ.modOver_associatedSubfield_twist t (ModOver.ball_zero (ι := ι))

def values (u : Posn) : Set (Φ.Star.Mod ι) := {Y | ∃ R, Φ.Exact R ∧ (∀ v : Posn, |v.1| ≤ 1 → ModOver (Maass.old Φ.consts) (R v)) ∧ R u = Y}

def IsValue (u : Posn) (Y : Φ.Star.Mod ι) : Prop := ∀ θ > 0, Y ⊔ ball θ ∈ closure (Φ.values u)

variable {Φ} {Y : Φ.Star.Mod ι} {Z : Φ.Star.Mod κ} {X : Φ.Star.Sub ι}

theorem sup_ball_mem (p : 0 ≤ θ) (y : Y ∈ closure (Φ.values u)) : Y ⊔ ball θ ∈ closure (Φ.values u) :=
  map_mem_closure (f := (· ⊔ ball θ)) (by fun_prop) y fun _ ⟨_, r, o, e⟩ =>
    ⟨_, r.sup (.ball p), fun v l => Class.sup _ (o v l) (Φ.modOver_associatedSubfield_ball θ), by rw [← e]⟩

theorem IsValue.map (y : Φ.IsValue u Y) (f : Mat ι κ) : Φ.IsValue u (Y.map f) := fun θ p => by
  simpa [Lin.Sub.map_sup, sup_assoc] using sup_ball_mem p.le <| map_mem_closure (t := Φ.values u) (continuous_mod_map f) (y θ p) fun _ ⟨_, r, o, e⟩ =>
    ⟨_, r.map f, fun v l => Class.map _ (o v l), by rw [← e]⟩

protected theorem IsValue.move (y : Φ.IsValue u Y) (g) : Φ.IsValue u (move g Y) := fun θ p => by
  simpa using map_mem_closure (t := Φ.values u) (continuous_move g) (y θ p) fun _ ⟨_, r, o, e⟩ => ⟨_, r.move g, fun v l => ModOver.move g (o v l), by rw [← e]⟩

theorem isValue_ball : Φ.IsValue u (ball 0 : Φ.Star.Mod ι) := fun _ p => sup_ball_mem p.le (subset_closure ⟨_, .ball le_rfl, fun _ _ => ModOver.ball_zero, rfl⟩)

theorem IsValue.inf_comap (y : Φ.IsValue u Y) (z : Φ.IsValue u Z) (l : Y ≤ ball 0) (f : Mat ι κ) : Φ.IsValue u (Y ⊓ Z.comap f) := fun θ p => by
  refine isClosed_closure.mem_of_tendsto (tendsto_inf_comap l Z f θ) ((eventually_ge_atTop θ).mono fun k l => ?_)
  have q := p.trans_le l
  have := sup_ball_mem p.le <| map_mem_closure₂ (f := fun Y Z => Y ⊓ (Z ⊔ ball k).comap f) (u := Φ.values u) (by fun_prop) (y k q) (z k q)
    fun _ ⟨_, r, o, e⟩ _ ⟨_, r', o', e'⟩ =>
      ⟨_, r.inf_comap r' f q.le, fun v l => Class.inf _ (o v l) (Class.comap _ (Class.sup _ (o' v l) (Φ.modOver_associatedSubfield_ball k))), by rw [← e, ← e']⟩
  rwa [sup_right_idem, sup_comm Y, sup_inf_assoc_of_le _ (by grw [← le_sup_right, ← ball_le_comap]), sup_comm (ball k), sup_assoc, ball_sup_ball,
    min_eq_right l] at this

theorem isBounded_iff : Φ.IsBounded X ↔ Maass.old Φ.consts X ∧ ∀ u : Posn, |u.1| ≤ 1 → Φ.IsValue u (lat X) := by
  have k {R u θ} (r : Φ.Exact R) (l : |u.1| ≤ 1) (p : 0 < θ) :
      edist (lat X ⊔ ball θ) (R u ⊔ ball θ) = .ofReal (len (R u) (sub X ⊔ ball θ) + len (lat X) (R u ⊔ ball θ)) := by
    rw [edist_comm, edist_sup_ball (r.le l) (lat_le_ball _), len_lat_sup_ball (r.le l) _ p.le]
  refine ⟨fun x => ⟨x.old, fun u l θ p => EMetric.mem_closure_iff.2 fun ε e => ?_⟩, fun x => ⟨x.1, fun {u} θ l ε e => ?_⟩⟩
  · obtain ⟨δ, -, d, e⟩ := ENNReal.lt_iff_exists_real_btwn.1 e
    obtain ⟨R, r, o, h⟩ := x.near θ l δ (by simpa using d)
    exact ⟨_, ⟨_, r.sup (.ball p.le), fun v l => Class.sup _ (o v l) (Φ.modOver_associatedSubfield_ball θ), rfl⟩, by grw [k r l p, h]; exact e⟩
  obtain p | p := le_or_gt θ 0
  · exact ⟨_, .ball le_rfl, fun _ _ => ModOver.ball_zero, by
      rw [len_of_le (le_sup_of_le_right (ball_le_ball p)), len_of_le (le_sup_of_le_left (lat_le_ball _))]; linarith⟩
  have c : Tendsto (· ⊔ ball θ) (𝓝 (lat X ⊔ ball θ)) (𝓝 (lat X ⊔ ball θ)) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  obtain ⟨_, h, R, r, o, rfl⟩ := mem_closure_iff_nhds.1 (x.2 u l θ p) _ (EMetric.tendsto_nhds.1 c _ (ENNReal.ofReal_pos.2 e))
  exact ⟨R, r, o, ((ENNReal.ofReal_lt_ofReal_iff e).1 (by rwa [← k r l p, edist_comm])).le⟩

variable [Φ.Generates]

theorem IsValue.saturate (y : Φ.IsValue u Y) : Φ.IsValue u (lat (span Y)) := fun θ p => by
  refine isClosed_closure.mem_of_tendsto (tendsto_saturate Y p.le) ((eventually_ge_atTop 0).mono fun k l => ?_)
  have := map_mem_closure (f := fun Y => twist (-k) Y ⊓ ball 0 ⊔ ball θ) (t := Φ.values u) (by fun_prop) (y (k + θ) (by positivity))
    fun _ ⟨_, r, o, e⟩ => ⟨_, r.twist_neg l p.le,
      fun v l => Class.sup _ (Class.inf _ (Φ.modOver_associatedSubfield_twist _ (o v l)) ModOver.ball_zero) (Φ.modOver_associatedSubfield_ball θ), by rw [← e]⟩
  rwa [Hom.map_sup, twist_ball, neg_add_cancel_left, sup_comm (twist _ Y), sup_inf_assoc_of_le _ (ball_le_ball p.le), sup_comm (ball θ), sup_right_idem] at this

theorem isBounded_of_bounded (x : Φ.bounded X) : Φ.IsBounded X := by
  let P : SubField Φ.Star :=
    { Mem X := ∀ u : Posn, |u.1| ≤ 1 → Φ.IsValue u (lat X)
      top _ _ := by simpa using isValue_ball
      inf x y u l := by simpa [lat_inf] using (x u l).inf_comap (y u l) (lat_le_ball _) 1
      map {_ _ _ _ f _} x u l := by simpa using ((x u l).map f).saturate
      comap {_ _ _ _ f _} x u l := by simpa [lat_comap, inf_comm] using isValue_ball.inf_comap (x u l) le_rfl f
      perm_mem g _ x u l := by simpa using (x u l).move g
      closed _ _ := by
        simp only [IsValue, Set.ofPred_forall]
        exact isClosed_biInter fun _ _ => isClosed_biInter fun _ p => isClosed_closure.preimage (continuous_lat_sup_ball p) }
  exact isBounded_iff.2 ⟨SubField.sInf_apply.1 x _ fun _ _ _ h => h.old, SubField.sInf_apply.1 x P fun _ _ _ h => (isBounded_iff.1 h).2⟩

variable [HasCopies L]

omit [Φ.Generates] in
theorem bounded_of_exact {X : ℕ → Posn → Φ.K.Sub ι} (o : ∀ n u, Φ.plain (X n u)) (h : ∀ t, Φ.Exact fun u => lat (Φ.pow.lim (X · (u + t)))) (t) :
    Φ.bounded (Φ.pow.lim (X · t)) :=
  (isBounded_iff.2 ⟨Φ.lim_mem_closure_consts_of_plain (o · t), fun u _ _ p => sup_ball_mem p.le
    (subset_closure ⟨_, h (t - u), fun _ _ => ModOver.lat (Φ.lim_mem_closure_consts_of_plain (o · _)), by simp⟩)⟩).bounded

omit [Φ.Generates] in
theorem bounded_of_ht {A : ℕ → L.Sub ι} {H : ℝ} (h : ∀ n, Bdl (A n) ∧ ht (A n) ≤ H) : Φ.bounded (Φ.pow.lim fun n => Φ.old (A n)) :=
  bounded_of_exact (X := fun n _ => Φ.old (A n)) (fun _ _ => Φ.plain_baseSubspace _) (fun _ => .old h) 0

theorem isValued_bounded : IsValued Φ.bounded where
  const := ⟨Φ.consts, sInf_le fun _ _ _ h => bounded_of_ht fun n => neutral_iff_le.1 (h n), Φ.rich_constants₂, sInf_le fun _ _ _ h => h.old,
    fun _ _ _ _ => Φ.red_sup_consts⟩
  ball p := let ⟨_, _, _, ⟨ϖ⟩⟩ := Φ.exists_generator_jump p.le 0 Set.countable_empty
    ϖ.act_jump (u := 0) abs_zero.le ▸ ModOver.act (ϖ.bounded 0) ModOver.ball_zero

end HugePrime
end RankTwoForms.Integers
