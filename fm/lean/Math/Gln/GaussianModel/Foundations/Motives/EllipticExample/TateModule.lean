import Gln.GaussianModel.Foundations.Motives.EllipticExample.Defs

noncomputable section
namespace GaussianFoundations.Motives.Example
open PadicInt Matrix Filter Topology

variable {ℓ r : ℕ} [hℓ : Fact ℓ.Prime] {A : Type*} [AddCommGroup A]

theorem pow_dvd_iff {x : ℤ_[ℓ]} {n : ℕ} : (ℓ : ℤ_[ℓ]) ^ n ∣ x ↔ toZModPow n x = 0 := by
  rw [← RingHom.mem_ker, ker_toZModPow, Ideal.mem_span_singleton]

theorem pow_dvd_iff_norm {x : ℤ_[ℓ]} {n : ℕ} : (ℓ : ℤ_[ℓ]) ^ n ∣ x ↔ ‖x‖ ≤ (ℓ : ℝ) ^ (-n : ℤ) := by
  rw [norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]

def Embeds (q : ℕ → (Fin r → ℤ_[ℓ]) →+ A) : Prop := ∀ n v, q n v = 0 ↔ ∀ i, (ℓ : ℤ_[ℓ]) ^ n ∣ v i

variable {q : ℕ → (Fin r → ℤ_[ℓ]) →+ A} {v w : Fin r → ℤ_[ℓ]} {n : ℕ}

theorem Embeds.eq_iff (h : Embeds q) : q n v = q n w ↔ ∀ i, (ℓ : ℤ_[ℓ]) ^ n ∣ v i - w i := by
  rw [← sub_eq_zero, ← map_sub, h]; rfl

theorem Embeds.dist_le (h : Embeds q) : q n v = q n w ↔ dist v w ≤ (ℓ : ℝ) ^ (-n : ℤ) := by
  rw [h.eq_iff, dist_pi_le_iff (by positivity)]
  simp only [pow_dvd_iff_norm, dist_eq_norm]

theorem Embeds.ext (h : Embeds q) (e : ∀ n, q n v = q n w) : v = w :=
  funext fun i => ext_of_toZModPow.1 fun n => by simpa [pow_dvd_iff, sub_eq_zero] using h.eq_iff.1 (e n) i

theorem Embeds.of_one (zero : ∀ v, q 0 v = 0) (succ : ∀ n v, ℓ • q (n + 1) v = q n v)
    (one : ∀ v, q 1 v = 0 → ∀ i, (ℓ : ℤ_[ℓ]) ∣ v i) : Embeds q := by
  have add (m n v) : ℓ ^ n • q (m + n) v = q m v := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_smul, ← add_assoc, succ, ih]
  intro n
  induction n with
  | zero => simp [zero]
  | succ n ih =>
    intro v
    suffices (∀ i, (ℓ : ℤ_[ℓ]) ∣ v i) → (q (n + 1) v = 0 ↔ ∀ i, (ℓ : ℤ_[ℓ]) ^ (n + 1) ∣ v i) from
      ⟨fun e => (this (one v (by rw [← add 1 n, add_comm, e, smul_zero]))).1 e,
        fun e => (this fun i => (dvd_pow_self _ n.succ_ne_zero).trans (e i)).2 e⟩
    intro h
    choose w hw using h
    obtain rfl : v = ℓ • w := by ext1 i; simp [hw]
    rw [map_nsmul, succ, ih]
    exact forall_congr' fun i => by rw [hw, pow_succ', mul_dvd_mul_iff_left (mod_cast hℓ.out.ne_zero)]

variable (ℓ r A) in
structure Frame where
  pt : ℕ → (Fin r → ℤ_[ℓ]) →+ A
  succ : ∀ n v, ℓ • pt (n + 1) v = pt n v
  embeds : Embeds pt
  one (P) : ℓ • P = 0 → ∃ v, pt 1 v = P

theorem exists_basis [Module (ZMod ℓ) A] (card : Nat.card A = ℓ ^ r) : Nonempty ((Fin r → ZMod ℓ) ≃+ A) := by
  have : Finite A := Nat.finite_of_card_ne_zero (card ▸ pow_ne_zero _ hℓ.out.ne_zero)
  rw [Module.natCard_eq_pow_finrank (K := ZMod ℓ), Nat.card_zmod] at card
  exact ⟨(Module.finBasisOfFinrankEq (ZMod ℓ) A (Nat.pow_right_injective hℓ.out.two_le card)).equivFun.symm.toAddEquiv⟩

theorem exists_frame (div : ∀ P : A, ∃ Q, ℓ • Q = P) (card : Nat.card {P : A | ℓ • P = 0} = ℓ ^ r) : Nonempty (Frame ℓ r A) := by
  let T := (nsmulAddMonoidHom ℓ : A →+ A).ker
  obtain ⟨e⟩ := @exists_basis ℓ r _ T _ (AddCommGroup.zmodModule fun x => Subtype.ext x.2) card
  choose d hd using div
  let t (n : ℕ) (i : Fin r) : A := ℓ • d^[n] (e (Pi.single i 1))
  have ts (n i) : ℓ • t (n + 1) i = t n i := by simp only [t, Function.iterate_succ_apply', hd]
  have t0 (n i) : ℓ ^ n • t n i = 0 := by
    induction n with
    | zero => rw [pow_zero, one_smul]; exact (e _).2
    | succ n ih => rw [pow_succ, mul_smul, ts, ih]
  have cong {n i} {a b : ℕ} (h : (a : ZMod (ℓ ^ n)) = b) : a • t n i = b • t n i := by
    rw [nsmul_eq_mod_nsmul a (t0 n i), nsmul_eq_mod_nsmul b (t0 n i), (ZMod.natCast_eq_natCast_iff' ..).1 h]
  let q (n : ℕ) : (Fin r → ℤ_[ℓ]) →+ A := .mk' (fun v => ∑ i, (toZModPow n (v i)).val • t n i) fun v w => by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (cong (by simp)).trans (add_smul ..)
  have succ (n v) : ℓ • q (n + 1) v = q n v := by
    simp only [q, AddMonoidHom.mk'_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_comm, ts]
    exact cong (by rw [ZMod.natCast_zmod_val, ZMod.natCast_val, cast_toZModPow _ _ n.le_succ])
  have sum (z : Fin r → ℕ) : ∑ i, z i • t 1 i = e fun i => z i := by
    rw [show (fun i => (z i : ZMod ℓ)) = ∑ i, z i • Pi.single i 1 by ext; simp [Pi.single_apply]]
    simp only [t, Function.iterate_one, hd, map_sum, map_nsmul, AddSubmonoidClass.coe_finsetSum, AddSubgroup.coe_nsmul]
  refine ⟨q, succ, .of_one (fun v => ?_) succ fun v h i => ?_, fun P hP => ?_⟩
  · simp only [q, AddMonoidHom.mk'_apply, show ∀ i, t 0 i = 0 from fun i => (e _).2, smul_zero, Finset.sum_const_zero]
  · have := congrFun (e.map_eq_zero_iff.1 (Subtype.ext ((sum _).symm.trans h))) i
    rw [← pow_one (ℓ : ℤ_[ℓ]), pow_dvd_iff, ← ZMod.natCast_zmod_val (toZModPow 1 (v i)), ZMod.natCast_eq_zero_iff]
    exact (pow_one ℓ).dvd.trans ((ZMod.natCast_eq_zero_iff ..).1 this)
  · refine ⟨fun i => ((e.symm ⟨P, hP⟩ i).val : ℕ), Eq.trans ?_ ((sum fun i => (e.symm ⟨P, hP⟩ i).val).trans (by simp))⟩
    simp only [q, AddMonoidHom.mk'_apply]
    exact Finset.sum_congr rfl fun i _ => cong (by simp only [ZMod.natCast_zmod_val, map_natCast])

namespace Frame
variable (F : Frame ℓ r A)

theorem zero (v) : F.pt 0 v = 0 := (F.embeds 0 v).2 (by simp)

theorem exists_eq {P} (h : P ∈ tateModule ℓ A) : ∃ v, ∀ n, F.pt n v = P n := by
  have one (n v) : F.pt (n + 1) (ℓ ^ n • v) = F.pt 1 v := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_smul, map_nsmul, F.succ, ih]
  have ex (n) : ∃ v, F.pt n v = P n := by
    induction n with
    | zero => exact ⟨0, by simp [h.1]⟩
    | succ n ih =>
      obtain ⟨v, hv⟩ := ih
      obtain ⟨w, hw⟩ := F.one (P (n + 1) - F.pt (n + 1) v) (by rw [smul_sub, h.2, F.succ, hv, sub_self])
      exact ⟨v + ℓ ^ n • w, by rw [map_add, one, hw, add_sub_cancel]⟩
  have closed (n) : IsClosed {v | F.pt n v = P n} := by
    obtain ⟨w, hw⟩ := ex n
    simp only [← hw, F.embeds.dist_le]
    exact Metric.isClosed_closedBall
  obtain ⟨v, hv⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun n => {v | F.pt n v = P n})
    (fun n v (e : _ = _) => show _ = _ by rw [← F.succ, e, h.2]) ex (closed 0).isCompact closed
  exact ⟨v, Set.mem_iInter.1 hv⟩

def equiv : (Fin r → ℤ_[ℓ]) ≃+ tateModule ℓ A :=
  .ofBijective ((AddMonoidHom.pi F.pt).codRestrict (tateModule ℓ A) fun v => ⟨F.zero v, (F.succ · v)⟩)
    ⟨fun _ _ e => F.embeds.ext (congrFun (congrArg Subtype.val e)), fun P => (F.exists_eq P.2).imp fun _ e => Subtype.ext (funext e)⟩

theorem pt_smul (c : ℤ_[ℓ]) : F.pt n (c • v) = c.appr n • F.pt n v := by
  rw [← map_nsmul, F.embeds.eq_iff]
  exact fun i => by simpa [sub_mul] using (Ideal.mem_span_singleton.1 (appr_spec n c)).mul_right (v i)

theorem exists_matrix (φ : A →+ A) : ∃ M : Matrix (Fin r) (Fin r) ℤ_[ℓ], ∀ n v, φ (F.pt n v) = F.pt n (M *ᵥ v) := by
  choose M hM using fun i => F.exists_eq (P := fun n => φ (F.pt n (Pi.single i 1)))
    ⟨by simp [F.zero], fun n => by rw [← map_nsmul, F.succ]⟩
  refine ⟨(Matrix.of M)ᵀ, fun n v => ?_⟩
  rw [mulVec_transpose, vecMul_eq_sum]
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp only [map_sum, F.pt_smul, map_nsmul, ← hM]
  rfl

theorem exists_rep {G : Type*} [Monoid G] [TopologicalSpace G] (act : G → A →+ A) (one : ∀ P, act 1 P = P)
    (mul : ∀ g h P, act (g * h) P = act g (act h P)) (cont : ∀ P g, ∀ᶠ h in 𝓝 g, act h P = act g P) :
    ∃ ρ : G →ₜ* Matrix (Fin r) (Fin r) ℤ_[ℓ], ∀ g n v, act g (F.pt n v) = F.pt n (ρ g *ᵥ v) := by
  choose ρ h using fun g => F.exists_matrix (act g)
  refine ⟨⟨⟨⟨ρ, ?_⟩, fun a b => ?_⟩, continuous_matrix fun i j => ?_⟩, h⟩
  · exact mulVec_injective (funext fun v => F.embeds.ext fun n => by rw [← h, one, one_mulVec])
  · exact mulVec_injective (funext fun v => F.embeds.ext fun n => by simp only [← mulVec_mulVec, ← h, mul])
  have : Continuous fun g => ρ g *ᵥ Pi.single j 1 := continuous_iff_continuousAt.2 fun g => Metric.tendsto_nhds.2 fun ε hε => by
    obtain ⟨n, hn⟩ := exists_pow_neg_lt ℓ hε
    filter_upwards [cont (F.pt n (Pi.single j 1)) g] with a e
    rw [h, h, F.embeds.dist_le] at e
    exact e.trans_lt hn
  exact ((continuous_apply i).comp this).congr (by simp)

end Frame
end GaussianFoundations.Motives.Example
