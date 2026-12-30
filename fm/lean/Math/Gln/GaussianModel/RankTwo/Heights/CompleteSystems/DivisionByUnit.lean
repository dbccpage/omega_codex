import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.ColengthBaseInvariance
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Hull

noncomputable section
namespace RankTwoForms.Heights.Complete.Frame.IsUnit
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Component Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝓢 : Surface K P} {X Z : Frame K P} {S : Set Site} {ε H : ℝ} {g : K.Sub Unit}
  {J Y : K.Mod Unit} {v : Weight P} {e : P → ℝ} (u : X.IsUnit 𝓢 S H ε g) (x : X.Valid)
include u

theorem lat_le : lat g ≤ X.lat := inf_le_inf_right _ (sub.mono u.le)

theorem lies : Lies S (lat g) := lies_lat.2 u.on_sites

include x

theorem le_share (o : v = 𝓢.w ∨ v = 𝓢.g) (h : ∀ z, e z ∈ Set.Icc 0 H) (p : 0 ≤ H) : v e - ε ≤ X.share v e (lat g) := by
  have := u.lat_le
  have b : Bdd e := ⟨H, fun z => (abs_of_nonneg (h z).1).trans_le (h z).2⟩
  have : v.IsMean := by rcases o with rfl | rfl <;> infer_instance
  have full : H - ε ≤ X.share v (fun _ => H) (lat g) := by
    have a := x.share_le 𝓢.w u.lat_le fun _ => p; have b := x.share_le 𝓢.g u.lat_le fun _ => p
    have c : _ ≤ X.share 𝓢.w (fun _ => H) _ + _ := u.generates
    simp at a b; rcases o with rfl | rfl <;> linarith
  have lip := v.lenShare_vanish_le_add X.lat X.kernel (fun _ => H) e (lat g)
  have rest : (v fun z => max (H - e z) 0 * exc (span (lat g)) (X.kernel z)) ≤ v fun z => X.rank * (H - e z) := by
    refine v.mono fun z => ?_
    rw [max_eq_left (sub_nonneg.2 (h z).2), mul_comm, span_lat, ← x.rank_eq z]
    gcongr; exacts [sub_nonneg.2 (h z).2, u.le]
  rw [x.lenShare_eq, x.lenShare_eq] at lip
  rw [Weight.const_mul, Weight.map_sub, show (v fun _ => H) = H by simp] at rest
  exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left full x.rank_pos.le]) x.rank_pos

theorem len_mul (y : Lies Sᶜ Y) (j : Lies Sᶜ J) (w : Y ≲ J) : (X.toSpace • Z).len (lat g * Y) (lat g * J) = Z.len Y J := by
  have := u.lies
  rw [Frame.len, len_mul_right .., fibreRank_lat, u.rk_eq, κ_smul, toSpace_smul, Space.mul_rank, mul_left_comm, mul_div_mul_left _ _ x.rank_pos.ne']; rfl

theorem exists_div (z : Z.Valid) (d : Disjoint S Z.sites) (i : J ≤ (X.toSpace • Z).lat) (w : (X.toSpace • Z).lat ≲ J) (p : 0 ≤ H) :
    ∃ Y ≤ Z.lat, Z.lat ≲ Y ∧ Z.len Z.lat Y = (X.toSpace • Z).len (lat g * Z.lat) J ∧
      ∀ v e, v = 𝓢.w ∨ v = 𝓢.g → (∀ z, e z ∈ Set.Icc 0 H) → Z.share v e Y ≤ (X.toSpace • Z).share v e J + ε := by
  have := u.lies; have := x.lies; have := z.lies; have := u.sites; have := u.lat_le; have r := x.rank_pos
  have d' := d.mono_left u.sites
  have n := z.smul x.1 d'; have eq := lat_smul x.1 z d'
  have le : lat g * Z.lat ≤ (X.toSpace • Z).lat := by rw [eq]; gcongr
  obtain ⟨U, c, j⟩ := exists_lies J
  obtain ⟨s⟩ := nonempty_spectator (Z := lat g) (fun h => r.ne (by simpa [u.rk_eq] using congrArg frk h.symm)) z.countable
    ((u.countable.union z.countable).union c)
  have top : lat g * Z.lat ≤ (sub (span (lat g))).pow Unit := smul_le_span_pow ..
  have cancel : s.down (lat g * Z.lat) = Z.lat := s.cancel z.lies
  refine ⟨s.down (lat g * Z.lat ⊓ J), (s.mono inf_le_left).trans cancel.le, ?_, ?_, fun v e o h => ?_⟩
  · simpa only [cancel] using s.within (by within : lat g * Z.lat ≲ lat g * Z.lat ⊓ J)
  · have := s.len_down (X := lat g * Z.lat) (Y := lat g * Z.lat ⊓ J) (by sites) (by sites) top (by within)
    rw [cancel, len_inf, span_lat, u.rk_eq] at this
    rw [Frame.len, Frame.len, ← this, κ_smul, toSpace_smul, Space.mul_rank, mul_left_comm, mul_div_mul_left _ _ r.ne']
  have b : Bdd e := ⟨H, fun z => (abs_of_nonneg (h z).1).trans_le (h z).2⟩
  have k (y) : Lies Z.sites (Z.vanish e y) := Lies.vanish z.lies (z.kernel_on y)
  have all : lat g * Z.lat ≲ᵤ fun y => lat g • Z.vanish e y := WithinAll.smul (by within_all) _ (by sites) fun y => by sites [k y]
  have all' : (X.toSpace • Z).lat ≲ᵤ (X.toSpace • Z).vanish e := .vanish b (.refl _)
  have down : X.rank * v.lenShare (Z.vanish e) (s.down (lat g * Z.lat ⊓ J)) = v.lenShare (fun y => lat g • Z.vanish e y) (lat g * Z.lat ⊓ J) := by
    rw [Weight.lenShare, ← Weight.const_mul]; refine congrArg v (funext fun y => ?_)
    rw [← s.len_down (by sites) (by sites [k y]) (inf_le_left.trans top) (by within [all.within y]), s.cancel (k y), span_lat, u.rk_eq]
  have quot := v.lenShare_mono (C := fun y => lat g • Z.vanish e y ⊔ lat g * Z.lat ⊓ J) (B := fun y => (X.toSpace • Z).vanish e y ⊔ lat g * Z.lat ⊓ J)
    (fun y => sup_le_sup_right (by
      have := z.kernel_on y
      rw [Space.vanish, vanish_apply, smul_sup_eq, smul_twist, smul_sub_eq]
      exact sup_le_sup ((twist _).mono le) (sub.mono (inf_le_left.trans le_sup_right))) _) (le_refl (lat g * Z.lat))
  rw [v.lenShare_quot inf_le_left _, v.lenShare_quot inf_le_left _, ← down] at quot
  have whole := v.lenShare_smul (lat g) (Z.vanish e) Z.lat (by sites) fun y => by sites [k y]
  rw [← mul_eq_smul, z.lenShare_eq, z.share_self v fun y => (h y).1, fibreRank_lat, u.rk_eq] at whole
  rw [whole, n.lenShare_eq, n.lenShare_eq, z.lenShare_eq] at quot
  have unit : (X.toSpace • Z).share v e (lat g * Z.lat) = _ := Space.share_mul_right x.1 z.1 d' v e (by sites)
  have := u.le_share x o h p; have := n.share_mono v (inf_le_right (a := lat g * Z.lat) (b := J)) fun y => le_refl (e y)
  suffices (X.toSpace • Z).share v e (lat g * Z.lat) - (X.toSpace • Z).share v e (lat g * Z.lat ⊓ J) ≤ v e - Z.share v e (s.down (lat g * Z.lat ⊓ J)) by linarith
  refine le_of_mul_le_mul_left ((mul_sub ..).trans_le (quot.trans_eq ?_)) n.rank_pos
  simp only [toSpace_smul, Space.mul_rank]; ring

end RankTwoForms.Heights.Complete.Frame.IsUnit
