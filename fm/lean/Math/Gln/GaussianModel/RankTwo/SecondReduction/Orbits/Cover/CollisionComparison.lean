import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Cover.Chart
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Cover.Taylor
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Jets.Fibre

noncomputable section
namespace RankTwoForms.Points.Far
open GaussianFoundations Maass Planes Filter Polynomial Topology Finset RankTwoForms.Integers.Orbits RankTwoForms.Integers.Orbits.Cover
open GaussianFoundations.Motives (Qbar)
open Angle (Jordan tile node jordan_tile jordan_univ volume_tile)
open MeasureTheory (volume)

variable {τ : Scale} {α κ κ' : Type} [Finite κ] [Finite κ'] {s : Set Angle} {t t' v θ : ℝ}

section
variable {R : (τ → Qbar) → Prop} [PolyClosed R]

theorem exists_short_compare {q : ℕ+} (p : (q : ℕ).Prime) (o : IsOper R fun _ => digits q 1) (fer : Fermat R q) {J : Finset FldInt} (d : (J : Set FldInt).Pairwise fun j k => Distinct R (intEmb j) (intEmb k))
    (S : Finset α) (x : α → Qbar) {D : α → ℝ} (z : 0 ≤ D) (z' : 0 ≤ v) (θ) : letI len := (Width.N τ).len
    ∃ T U, IsOper R T ∧ IsOper R U ∧ ∀ i f, max (T i f).natDegree (U i f).natDegree ≤ #J * len v i + (∑ k ∈ S, len (D k) i) * q ∧
      (len v i ≤ q * len θ i → (∏ j ∈ J, (X - C (intEmb j))) ^ len v i ∣ f - T i f - C (((q : ℕ) : Qbar) ^ len θ i) * U i f) ∧
      ∀ k ∈ S, Powers R (x k) → (∀ j ∈ J, (X - C (x k + (intEmb j))) ^ (len (D k) i + (len θ i + len θ i)) ∣ f) → (X - X ^ (q : ℕ) - C (x k)) ^ len (D k) i ∣ T i f := by
  classical
  obtain ⟨T, U, t, u, h⟩ := exists_compare p fer d ((Width.N τ).short_len θ) ((Width.N τ).short_len θ)
  have a := IsMonic.equation (R := R) (Q := .N τ) (s := J) (fun j _ => (fer j).1) fun _ _ => z'
  have b := (IsMonic.equation (Q := .N τ) (s := {k ∈ S | Powers R (x k)}) (fun _ m => (mem_filter.1 m).2) fun k _ => z k).expand_seq
    (Q' := (Width.N τ).times q) (q := fun _ => q) fun _ => rfl
  have n {α} (S : Finset α) c D i : ((Width.N τ).equation S c D i).natDegree = ∑ k ∈ S, (Width.N τ).len (D k) i := by
    rw [Width.equation, natDegree_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _]; simp [Width.root]
  refine ⟨_, _, (a.rem.add ((IsOper.mul a.poly).comp ((isOper_ofDigitBasis (q := q) (c := 1) (by simp)).comp (b.rem.comp (o.comp a.quo))))).comp t, a.rem.comp u,
    fun i f => ⟨?_, fun l => ?_, fun k m w e => ?_⟩⟩
  · have a f := natDegree_modByMonic_le f (a.monic i)
    simp only [n, sum_const, smul_eq_mul] at a
    refine max_le ((natDegree_add_le ..).trans (max_le (le_add_right (a _)) (natDegree_mul_le_of_le (by simp [n]) ?_))) (le_add_right (a _))
    grw [natDegree_le_natDegree (degree_ofDigitBasis _ p.two_le), natDegree_modByMonic_le _ (b.monic i), natDegree_expand, n, filter_subset]
  · have k := (prod_dvd_prod_of_dvd _ _ fun j _ => pow_dvd_pow _ l).trans (h i f).1
    rw [← prod_pow]
    convert dvd_sub (dvd_sub (dvd_sub k (dvd_modByMonic_sub (T i f) _)) ((dvd_modByMonic_sub (U i f) _).mul_left (C (((q : ℕ) : Qbar) ^ (Width.N τ).len θ i))))
      (dvd_mul_right _ (ofDigitBasis q 1 (digits q 1 (T i f /ₘ (Width.N τ).equation J (intEmb ·) (fun _ => v) i) %ₘ
        expand _ q ((Width.N τ).equation {k ∈ S | Powers R (x k)} x D i)))) using 1
    simp only [Width.equation, Width.root]; ring
  · beta_reduce
    rw [modByMonic_eq_sub_mul_div (digits q 1 _), map_sub, ofDigitBasis_digits _ p.two_le one_ne_zero, ofDigitBasis_expand_mul _ _ p.two_le, mul_sub, ← add_sub_assoc, modByMonic_add_div]
    refine dvd_sub ((h i f).2 _ _ e) ((Dvd.dvd.mul_right ?_ _).mul_left _)
    rw [Width.equation, Polynomial.prod_comp]
    exact .trans (by simp [Width.root, coord]) (dvd_prod_of_mem _ (mem_filter.2 ⟨m, w⟩))

variable {Q : Width τ} [Q.Linear] {L : Lin} [Ranked L] (𝒜 : Acts Q R L) {Y : L.Sub Unit} {m m' : τ → Qbar[X]}

theorem cond_eq_sup (o : 𝒜.Stable Y) (q : IsMonic R Q m t) : 𝒜.cond κ m Y = (𝒜.rem κ m).ker ⊔ Y.pow κ :=
  le_antisymm (fun x h => Lin.Sub.mem_sup.2 ⟨_, by simp [𝒜.rem_rem q q (by simp)], _, Lin.Map.mem_preimage.1 h, sub_add_cancel ..⟩)
    (sup_le (Lin.Map.preimage_mono _ bot_le) fun _ h => Lin.Map.mem_preimage.2 (𝒜.oper_mem q.rem o h))

theorem oper_mem_cond [Q.Full] {T} (o : 𝒜.Stable Y) (q : IsMonic R Q m t') (q' : IsMonic R Q m' t) (h : IsOper R T) (f : Q.Fits κ κ' T)
    (d : ∀ᶠ i in τ.𝒰, ∀ p, m' i ∣ T i (m i * p)) {x} (k : x ∈ 𝒜.cond κ m Y) : 𝒜.oper κ κ' T x ∈ 𝒜.cond κ' m' Y := by
  obtain ⟨_, ⟨y, rfl⟩, z, b, e⟩ := AddSubgroup.mem_sup.1 ((𝒜.mem_cond_iff o q).1 k)
  rw [𝒜.mem_cond_iff o q', 𝒜.emb_oper h f, ← e, map_add, Acts.smul, 𝒜.run_run h (.mul q.poly)]
  exact AddSubgroup.add_mem_sup (𝒜.run_mem_ideal q' (h.comp (.mul q.poly)) d y) (𝒜.run_mem_coeffsIn o h b)

theorem excess_inf_inf_le_sum_excess (S : Finset α) (Y Z : α → L.Sub κ) : exc (S.inf Y) (S.inf Z) ≤ ∑ k ∈ S, exc (Y k) (Z k) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons _ _ _ h => grw [inf_cons, inf_cons, sum_cons, excess_inf_inf, h]

end

variable {L : Lin} [World L] {W : AllFields τ L} [Sheaves L] [Places L] {F : Far W} [F.Principal] [Countable F.I] {w : α → F.I → Qbar} {D : α →₀ ℝ} {A : α → F.K.Sub Unit}
  {J : F.I → Finset FldInt}

theorem Polys.exists_operator (P : F.Polys) (h : ∀ k, w k ∈ F.integralSequences) (z : 0 ≤ D) (l : F.IsArc J s) (z' : 0 ≤ v) (p : 0 < θ) :
    ∃ T, IsOper F.Integral T ∧ (∀ y, y - P.high.res.run T y ∈ P.zeros 0 s v) ∧ ∀ k ∈ D.support, ∀ᶠ i : F.scale in F.scale.𝒰, ∀ f,
      (X - X ^ (F.q i.1 : ℕ) - C (w k i.1)) ^ F.low.len (D k) i ∣ T i (F.modulus (w k) J (D k + (θ + θ)) i * f) := by
  choose T U a b e using fun i => exists_short_compare (R := W.Integral (W.primes.div (F.p i))) (J := J i) (F.prime_q i)
    (isOper_digits_at _ (F.q i) 1) (fun _ => ⟨powers_intEmb .., powers_fermat ..⟩)
    (fun j a k b n => ⟨intEmb_injective.ne n, by simpa using powers_inv_intEmb (W := W) (l.apart i a b n)⟩) D.support (w · i) z z' θ
  have short : Short fun i : F.scale => #(J i.1) * F.low.len v i + (∑ k ∈ D.support, F.low.len (D k) i) * F.q i.1 :=
    ⟨⌈v⌉₊ + ∑ k ∈ D.support, ⌈D k⌉₊, .of_forall fun i => by
      have c : #(J i.1) ≤ F.q i.1 := (l.card _).trans_le ((card_le_univ _).trans_eq (ZMod.card _))
      have k v : F.low.len v i ≤ ⌈v⌉₊ * τ.N i.2 := (F.low.len_mono (Nat.le_ceil v) i).trans (Width.len_nat ..).le
      dsimp only; grw [c, k, sum_le_sum fun j _ => k (D j), ← sum_mul]; exact le_of_eq (by ring)⟩
  have x : IsOper F.Integral fun i => T i.1 i.2 :=
    isOper_along_of_add (fun i => (a i.1).linear _) (.of_forall fun i => by exact a i) short fun i f => le_add_left (max_le_iff.1 (e i.1 i.2 f).1).1
  have y : IsOper F.Integral fun i => U i.1 i.2 :=
    isOper_along_of_add (fun i => (b i.1).linear _) (.of_forall fun i => by exact b i) short fun i f => le_add_left (max_le_iff.1 (e i.1 i.2 f).1).2
  refine ⟨_, x, fun f => ?_, fun k m => eventually_along.2 ((F.mem_integers_iff_eventually_powers_integral.1 (h k)).mono fun i h => .of_forall fun n f => (e i n _).2.2 k m h fun j m => ?_)⟩
  · have q := IsOper.mul (Planes.IsPoly.const (P.kills p).2.1)
    have d := (IsOper.id.sub x).sub (q.comp y)
    have := P.high.res.run_add (d.add (q.comp y)) x f
    rw [Acts.run_add _ d (q.comp y), ← Acts.run_run _ q y, ← Acts.smul, Acts.smul_kills _ (P.kills p).2, add_zero] at this
    simp only [sub_add_cancel, Acts.run_id] at this
    rw [sub_eq_of_eq_add this]
    rw [← P.ideal_eq_zeros (zero_mem _) l z']
    refine Acts.run_mem_ideal _ (F.isMonic_modulus (zero_mem _) l.density z') d (eventually_along.2 ?_) f
    filter_upwards [(F.tendsto_q.atTop_mul_const p).eventually_gt_atTop v] with i lt
    filter_upwards [Tendsto.eventually_lt ((Width.N τ).ratio_len z') (Tendsto.const_mul _ ((Width.N τ).ratio_len p.le)) lt] with n lt f
    rw [← mul_div_assoc] at lt
    simpa only [modulus, equation, Pi.zero_apply, zero_add] using! (e i n f).2.1 (mod_cast ((div_lt_div_iff_of_pos_right (mod_cast τ.N_pos n)).1 lt).le)
  · refine (pow_dvd_pow_of_dvd_of_le (dvd_prod_of_mem (fun j => X - C (w k i + intEmb j)) m) ?_).mul_right _
    grw [Width.len_add_len_le _ p.le p.le, Width.len_add_len_le _ (z k) (by positivity)]; rfl

variable (κ w A D J) in
def Polys.collision (P : F.Polys) (θ : ℝ := 0) : F.K.Sub κ := D.support.inf fun k => P.high.cond κ (F.modulus (w k) J (D k + θ)) (A k)

namespace Chart
variable (P : F.Chart) {x : Row α P.low}

variable (w A D x) in
structure Collision : Prop where
  int (k) : w k ∈ F.integralSequences
  pt (k i) : x.pt k i = (P.c i.1 : Qbar)⁻¹ * w k i.1
  on (k) : On P.low.sitesᶜ (A k)
  nonneg : 0 ≤ D

variable {P} (h : P.Collision w D A x)
include h

namespace Collision

theorem stable (k) : P.high.Stable (A k) := P.high.stable (P.sites_high ▸ h.on k)

theorem relations_eq : x.relations κ A D = D.support.inf fun k => P.high.cond κ (fun i : F.scale => expand _ (F.q i.1) (x.root k (D k) i)) (A k) :=
  inf_congr rfl fun k _ => by rw [Acts.cond, (P.rem_high (x.isMonic_root k (h.nonneg k))).1]; rfl

theorem oper_mem {T} {m : α → F.scale → Qbar[X]} {t : α → ℝ} (o : IsOper F.Integral T) (q : ∀ k, IsMonic F.Integral F.high (m k) (t k))
    (d : ∀ k ∈ D.support, ∀ᶠ i : F.scale in F.scale.𝒰, ∀ p, (x.root k (D k) i).comp (P.u i.1) ∣ T i (m k i * p)) (l : mass D ≤ Nat.card κ') {y}
    (a : y ∈ ValuedField.red (D.support.inf fun k => P.high.cond κ (m k) (A k))) :
    P.toU κ' (P.high.res.run T (P.high.res.emb κ y)) ∈ ValuedField.red (x.relations κ' A D) := by
  have o' := P.isOper_Ψ.comp o
  obtain ⟨n, f⟩ := (o'.fits (Q := F.high) (κ := κ)).exists
  have := x.times_mem_red h.nonneg l h.on .one <| P.high.oper_mem_red (Z := x.relations (Fin n) A D) o' (fun y a => by
    rw [h.relations_eq]
    refine Lin.Sub.mem_finsetInf.2 fun k i => oper_mem_cond _ (h.stable k) (q k) (isMonic_high (x.isMonic_root k (h.nonneg k))) o' f ?_ (Lin.Sub.mem_finsetInf.1 a k i)
    filter_upwards [d k i, P.c_ne] with i d c p
    obtain ⟨g, e⟩ := d p
    exact ⟨_, e ▸ digits_comp_mul _ _ (two_le_q _) c⟩) a
  simp only [Acts.times, one_mul] at this
  rwa [(P.oper_eq .id .id fun i j r _ => by simp [pow_add, pow_mul]).2, Acts.oper_oper_of_fits _ .id o' f, ← Acts.proj_run _ o', ← Acts.run_run _ P.isOper_Ψ o] at this

theorem compare (l : F.IsArc J s) (f : mass D + 1 ≤ Nat.card κ) : ValuedField.red (P.collision κ w D A J) ≤
    (P.high.res.oper κ κ P.Ψ).preimage (ValuedField.red (x.relations κ A D) ⊔ P.arc 0 s (Nat.card κ) κ) := by
  have z k : 0 ≤ D k := h.nonneg k
  have q k {θ} (p : 0 ≤ θ) := F.isMonic_modulus (h.int k) l.density (add_nonneg (z k) p)
  refine excess_eq_zero₂.1 (le_antisymm (ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (f := fun θ => ∑ _ ∈ D.support, (θ + θ) * volume.real s)
    ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds) ?_) (exc_nonneg ..))
  filter_upwards [Ioo_mem_nhdsGT one_half_pos] with θ ⟨p, lt⟩
  have p' : 0 ≤ θ + θ := by positivity
  obtain ⟨T, a, b, c⟩ := P.exists_operator h.int h.nonneg l (Nat.cast_nonneg (Nat.card κ)) p
  refine (excess_mono₃ le_rfl (show ValuedField.red (P.collision κ w D A J (θ + θ)) ≤ _ from fun y m => ?_)).trans <|
    (Spec.excess_spec_le ..).trans <| (excess_inf_inf_le_sum_excess ..).trans <| sum_le_sum fun k _ => ?_
  · refine Lin.Map.mem_preimage.2 (Lin.Sub.mem_sup.2 ⟨_, h.oper_mem a (q · p') (fun k i => ?_) (by linarith) m, _,
      (P.toU_mem_arc l.jordan (by positivity) le_rfl).2 (b (P.high.res.emb κ y)), by simp [toU_emb]⟩)
    filter_upwards [c k i, P.c_ne] with i d n f
    refine .trans ?_ (d f)
    rw [Row.root, pow_comp]
    exact pow_dvd_pow_of_dvd ⟨C (P.c i.1 : Qbar), by
      rw [sub_comp, X_comp, C_comp, h.pt, u, coord, C_mul, ← mul_sub, mul_right_comm, ← C_mul, inv_mul_cancel₀ (mod_cast n), C_1, one_mul]⟩ _
  · have := le_mass h.nonneg k; have := z k; have := MeasureTheory.measureReal_le_one (μ := volume) (s := s)
    grw [cond_eq_sup _ (h.stable k) (q k le_rfl), cond_eq_sup _ (h.stable k) (q k p'), excess_sup_right_le,
      Acts.excess_ker_rem _ (q k le_rfl) (q k p') (fun i => pow_dvd_pow _ (F.low.len_mono (by linarith) i)) (by nlinarith) (by nlinarith)]
    linarith

end Collision
end Chart
end RankTwoForms.Points.Far
