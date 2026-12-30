import Gln.GaussianModel.SteinbergForms.Deformation.Sections.MixedCMPoints
import Gln.GaussianModel.SteinbergForms.Deformation.Sections.NearAdele
import Gln.GaussianModel.SteinbergForms.Deformation.Shells.Main
import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Deformation.TubeInvariance
import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Deformation.TubeComparison

noncomputable section

namespace SteinbergForms.Deform
open Abelian Sections SteinbergRankThree.Half MvPowerSeries IsLocalRing Function NumberField Topology
open Filter hiding Germ
open Fintype (card)
open scoped ComplexOrder Classical

variable [Datum] {c : Col} (S : Setup c)

theorem ellUnits.integralAt (d : ellUnits) : IntegralAt ℓ (baseReducedNorm d.1.1) :=
  (integralAt_of_le (x := algebraMap F M (baseReducedNorm d.1.1)) fun v m => by rw [AlgHom.commutes, absReducedNorm_algebraMap, ← absReducedNorm_apply, d.2 v (mem_primesOverEll.1 m), one_pow]).imp
    fun _ h => ⟨h.1, (isIntegral_algebraMap_iff (B := M)).1 (by simpa only [map_mul, map_natCast] using h.2)⟩

def Setup.Lifts' (d : ellUnits) (j : ℕ) (ψ : Germ Ix Ix Cl) : Prop := (∃ 𝕜 : Coef, ∀ i d, coeff d (ψ i) ∈ 𝕜.int) ∧
  ∃ χ : Germ Ix Ix S.P.ring, S.Acts (S.π ^ j • d.1.1) (χ.map S.P.res) ∧ ∃ ϖ, S.P.res ϖ = 0 ∧ ∀ i d, ‖coeff d (ψ i) - S.toCl (coeff d (χ i))‖₊ ≤ ‖S.toCl ϖ‖₊

open Shell in
theorem Setup.exists_admits : ∃ E : Tubes (blockOf c) S.q (S.φ.map S.toCl) (S.X.log.map S.e) S.Lifts, E.Admits S.Lifts' := by
  have L (d j ψ) : S.Lifts' d j ψ → Shell.Acts S (S.π ^ j • d.1.1) ψ := fun ⟨i, χ, a, ϖ, e, h⟩ =>
    ⟨i, χ, a, fun b => ⟨Germ.IsInt.gaussLe i le_rfl b, toCl_le S χ b, gaussLe_one.2 fun d => by simpa using (h b d).trans ((radius_spec S).2 _ e)⟩⟩
  rw [← block_eq S, ← q_eq]
  refine (dieudonne S).exists_admits (fun d => (S.exists_acts (ellUnits.integralAt d)).exists.imp fun _ ⟨_, a⟩ => Shell.exists_acts S a) (log_independent S) (fun b => ?_)
    (fun γ => L ⟨γ.1, le_ellUnits γ.2⟩) L
  obtain ⟨t, -, e⟩ := Shell.log_eq S b.1 b.2
  rw [e]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(b.1, b.1.2 - b.2), rfl, rfl⟩)

namespace Member
variable {S} {α : Type} [Finite α] [Nonempty α] {𝕜 : Coef} {x x' : Member c α} {π : 𝕜.int} {δ : D'} {j : ℕ} {κ κ' : ℝ} {χ : Germ Ix Ix 𝕜.int}
  {f : (S.model x'.toLat).fibre.Hom (S.model x.toLat).fibre}

theorem turns_of_length (e : algebraMap _ Whole π = S.toInt S.ϖ) (h : Close x x' (S.rep δ) κ) (m : Multiplies (S.rep (S.π ^ j • δ)) f.addr)
    (r : χ.map (S.red 𝕜) = f.germ.map S.toQuot) (o : 0 < κ) (lt : κ < κ') (g : ∀ k, Good π (S.scheme x.toLat) (x.sites S k) x.ray)
    (g' : ∀ k, Good π (S.scheme x'.toLat) (x'.sites S k) x'.ray) (fin : (χ.map (residue _)).IsFinite) (vol : x'.vol = x.vol)
    {γ : ellUnits} {ε} (a : S.Acts (S.π ^ j • γ.1.1) f.germ) (one : 1 ≤ κ') (err : 2 * (κ' ^ card Ix - 1) * x.vol < ε)
    (l : (x.series S).field ≤ 𝕜) (l' : (x'.series S).field ≤ 𝕜) (len : (χ.map (residue _)).length = (S.q ^ j) ^ card Ix) :
    Series.Moves S.q (fun _ => S.Lifts' γ) (x.series S) (x'.series S) 𝕜 1 ε := by
  have p := S.q_pos
  obtain ⟨ϖ, u⟩ := exists_uniformiser 𝕜
  obtain ⟨N, nl⟩ := exists_pow_lt_of_lt_one (inv_pos.2 ell_pos) (norm_lt e)
  refine ⟨j, fun b => ?_⟩
  have (s : Set.range fun k => x'.sites S (k + j)) := exists_lift e h m r o lt (s' := s) rfl
    (by obtain ⟨_, k, rfl⟩ := s; exact h.sites m k ▸ g k) (by obtain ⟨_, k, rfl⟩ := s; exact g' _)
  choose ψ ψr d d0 w using this
  have := ((x'.finite_sites S).subset (Set.range_comp_subset_range (· + j) _)).to_subtype
  filter_upwards [(@eventually_all _ _ this).2 fun s => ((tendsto_pow_atTop_atTop_of_one_lt S.one_lt_q).const_mul_atTop (d0 s)).eventually_ge_atTop (N * |b|)]
    with k big
  let s : Set.range fun k => x'.sites S (k + j) := ⟨_, k, rfl⟩
  refine ⟨fun a => (ψ s a).map (algebraMap _ Cl), fun z => ⟨⟨𝕜, fun i d => (coeff d (ψ s z i)).2⟩, ?_⟩, ?_⟩
  · obtain ⟨χ₀, q⟩ := S.exists_germ f.germ
    have := (ψr s z).trans (r.trans congr($(q.symm).map S.toQuot))
    exact ⟨χ₀, q ▸ a, _, res_ϖ S, fun i d =>
      S.norm_le_of_eq (x := algebraMap _ _ (coeff d (ψ s z i))) (y := S.toInt (coeff d (χ₀ i))) congr(coeff d ($this i))⟩
  have near := ((g k).near (g' (k + j)) u fin (fun a => S.residue_eq (ψr s a)) (fun _ => dvd_pow e u _) (mul_pos (pow_pos p j) (o.trans lt))
    (h.sites m k ▸ w s)).2 (S.q ^ j) ⟨by positivity, le_mul_of_one_le_right (by positivity) one⟩ (ε * (S.q ^ j) ^ card Ix)
  rw [len] at near
  refine (copies l l' (g k).1 (near ?_) (N := (⌊b * ·⌋₊)) fun t t0 => ?_).mono fun t h => by convert h using 1; ring
  · change _ * x'.vol - _ * x.vol < _
    rw [vol]; convert mul_lt_mul_of_pos_right err (pow_pos (pow_pos p j) (card Ix)) using 1; push_cast; ring
  refine (pow_dvd_pow_of_dvd (b := π ^ N) (Coef.dvd_iff.2 (by simpa using nl.le)) _).trans (pow_mul π .. ▸ pow_dvd_pow _ (Nat.le_succ_of_le (Nat.le_floor ?_)))
  grw [Nat.cast_mul, le_abs_self b, Nat.floor_le (by positivity), ← mul_assoc, big s, mul_assoc]

variable (S)

theorem moves' (vol : x'.vol = x.vol) : ∀ᶠ 𝕜 : Coef in atTop, ∀ (γ : ellUnits) (κ ε : ℝ), 1 ≤ κ → κ ^ card Ix < ℓ → 2 * (κ ^ card Ix - 1) * x.vol < ε →
    Close x x' (S.rep γ.1.1) κ → Close x' x (S.rep γ⁻¹.1.1) κ → Series.Moves S.q (fun _ => S.Lifts' γ) (x.series S) (x'.series S) 𝕜 1 ε := by
  filter_upwards [x.eventually_good S, x'.eventually_good S, eventually_ge_atTop (x.series S).field, eventually_ge_atTop (x'.series S).field, S.eventually_red]
    with 𝕜 ⟨π, e, g⟩ ⟨π', e', g'⟩ l l' red γ κ ε one small err h h'
  obtain rfl := (g 0).injective (e.trans e'.symm)
  obtain ⟨κ', lt, small, err⟩ := (((continuousAt_pow κ _).eventually_lt_const small).and
    ((by fun_prop : ContinuousAt (fun κ => 2 * (κ ^ card Ix - 1) * x.vol) κ).eventually_lt_const err)).exists_gt
  have o := one_pos.trans_le one
  have int := ellUnits.integralAt
  obtain ⟨j, ⟨f, m⟩, f', m'⟩ := ((S.exists_hom (int γ) (x'.stable S.integral) h.carries).and (S.exists_hom (int γ⁻¹) (x.stable S.integral) h'.carries)).exists
  have a := S.acts_germ f m
  have a' := S.acts_germ f' m'
  obtain ⟨χ, r⟩ := red _ _ a
  obtain ⟨χ', r'⟩ := red _ _ a'
  have i := comp_eq_pow a a' (by simp) r r'
  have fin := (i ▸ Germ.isFinite_pow _).of_comp
  have fin' := (comp_eq_pow a' a (by simp) r' r ▸ Germ.isFinite_pow _).of_comp
  have q := congrArg Germ.length i
  rw [fin.length_comp rfl, Germ.length_pow] at q
  refine turns_of_length e h m r o lt g g' fin vol a (one.trans lt.le) err l l' ((length_le e h m r o lt g g' fin vol small (Dvd.intro_left _ q)).antisymm
    (Nat.le_of_mul_le_mul_left (c := (S.q ^ j) ^ card Ix) ?_ (NeZero.pos _)))
  grw [← mul_pow, ← pow_add, ← q, length_le e h' m' r' o lt g' g fin' vol.symm small (Dvd.intro _ q)]

theorem turns {u : Addrˣ} (vol : x'.vol = x.vol) (h : Close x x' (S.act u.1) 1) (h' : Close x' x (S.act u⁻¹.1) 1) :
    Series.Turns S.q S.Lifts' (x.series S) (x'.series S) u := fun ε o => by
  obtain ⟨κ, lt, small, err⟩ := (((continuousAt_pow (1 : ℝ) (card Ix)).eventually_lt_const (u := (ℓ : ℝ)) (by simpa using (Fact.out : ℓ.Prime).one_lt)).and
    ((by fun_prop : ContinuousAt (fun κ => 2 * (κ ^ card Ix - 1) * x.vol) 1).eventually_lt_const (u := ε) (by simpa))).exists_gt
  have k : Continuous fun g : Addrˣ => S.act g.1 := S.continuous_act.comp Units.continuous_val
  exact ((((k.tendsto u).eventually (h.eventually lt)).and (((k.comp continuous_inv).tendsto u).eventually (h'.eventually lt))).comap fun d : ellUnits => unitAddr d.1).mono
    fun γ a => (moves' S vol).mono fun 𝕜 m => m γ κ ε lt.le small err (S.act_addr _ ▸ a.1) (S.act_addr _ ▸ a.2)

end Member
end SteinbergForms.Deform
