import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.Frame
import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.Statement

noncomputable section

open PeriodRingTheory Matrix Filter Topology

namespace FontaineMazurTheory.Automorphy.CMFields.Above

variable {ℓ : ℕ} [Fact ℓ.Prime]

open Local.Periods in
theorem exists_algebraMap_eq {x : Bmax ℓ} (h : ∀ g : GalK ℚ_[ℓ], g • x = x) : ∃ c, algebraMap ℚ_[ℓ] (Bmax ℓ) c = x := by
  have fixed (g : GalK ℚ_[ℓ]) : PeriodRingTheory.act ℓ (PadicAlgClosureIntegers₄ ℓ) g (toDeRham ℓ x) = toDeRham ℓ x := by rw [← toDeRham_smul, h]
  obtain ⟨y, hy⟩ := fixed_BdR (⊤ : Subgroup (GalK ℚ_[ℓ])) isOpen_univ fun g _ => fixed g
  simp only [hy, act_toB, deRhamPlusAction_embedding] at fixed
  obtain ⟨c, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ_[ℓ]) y).2 fun g =>
    ((toB ℓ (PadicAlgClosureIntegers₄ ℓ)).comp (emb ℓ ℤ_[ℓ] ℚ_[ℓ])).injective (fixed g)
  exact ⟨c, toDeRham_injective (ℓ := ℓ) (.trans (congrArg (toB ℓ (PadicAlgClosureIntegers₄ ℓ)) ((jB_algebraMap_eq_qp c).trans (emb_algebraMap c).symm)) hy.symm)⟩

open Local.Parameters.AtEll

local notation "𝕜" => PadicAlgCl ℓ
local notation "𝔹" => PeriodRing ℓ

variable {c η : PeriodRing ℓ}

theorem act_act (g h : GalK ℚ_[ℓ]) (x : 𝔹) : act g (act h x) = act (g * h) x := by rw [Local.Parameters.AtEll.act_mul]; rfl

theorem ofMax_injective : Function.Injective (ofMax ℓ) := fun a b e => by
  obtain ⟨l, one⟩ := Module.Projective.exists_dual_eq_one ℚ_[ℓ] (one_ne_zero (α := 𝕜))
  have := congrArg (fun x => coord l ((1 : 𝕜) • x)) e
  simp only [ofMax_apply, ofPoly_apply, coord_pure, one] at this
  exact Polynomial.C_injective (incl_injective (by rwa [one_smul, one_smul] at this))

theorem eq_zero_of_value (h : c ∈ fixed (Set.univ : Set (GalK ℚ_[ℓ]))) (zero : value ℓ c = 0) : c = 0 := by
  obtain ⟨k, span⟩ := exists_span (ℓ := ℓ) univ_mem
  obtain ⟨a, rfl⟩ : c ∈ LinearMap.range (Algebra.linearMap 𝕜 𝔹) := by
    refine Submodule.span_le.2 ?_ (span c h)
    rintro _ ⟨x, mem, rfl⟩
    obtain ⟨a, e⟩ := exists_algebraMap_eq (x := k.j x) fun g => ofMax_injective ((act_ofMax ..).symm.trans (mem g trivial))
    exact ⟨algebraMap _ _ a, ((ofMaxAlg ℓ).commutes a).symm.trans (congrArg (ofMaxAlg ℓ) e)⟩
  rw [(value_algebraMap a).symm.trans zero, map_zero]

theorem exists_norm (S : Subgroup (GalK ℚ_[ℓ])) (mem : η ∈ constants ℓ) : ∃ c ∈ fixed (S : Set (GalK ℚ_[ℓ])),
    (∀ g, value ℓ (act g η) = 1 → value ℓ (act g c) = 0) ∧ ∀ d : 𝔹, (∀ g ∈ S, act g η * d = 0) → c * d = d := by
  classical
  have smooth : IsLocallyConstant fun g : GalK ℚ_[ℓ] => act g η := (IsLocallyConstant.iff_eventually_eq _).2 fun g => by
    rw [← map_mul_left_nhds_one, eventually_map]
    exact (mem_constants.1 mem).mono fun h e => by rw [← act_act, e]
  obtain ⟨O, hO⟩ := (smooth.range_finite.subset (Set.image_subset_range _ S)).exists_finset
  have stable {g} (m : g ∈ S) (x) (hx : x ∈ O) : act g x ∈ O := by
    obtain ⟨h, mh, rfl⟩ := (hO x).1 hx
    exact (hO _).2 ⟨g * h, mul_mem m mh, (act_act ..).symm⟩
  refine ⟨∏ x ∈ O, (1 - x), fun g m => ?_, fun g one => ?_, fun d zero => ?_⟩
  · rw [map_prod]
    exact Finset.prod_nbij' (act g) (act g⁻¹) (stable m) (stable (inv_mem m)) (by simp [act_act]) (by simp [act_act]) (by simp)
  · rw [← Finset.mul_prod_erase _ _ ((hO η).2 ⟨1, one_mem S, by simp⟩), map_mul, value_mul (act_mem (sub_mem (one_mem _) mem) g)]
    · simp [one]
    refine act_mem (prod_mem fun x hx => sub_mem (one_mem _) ?_) g
    obtain ⟨h, -, rfl⟩ := (hO x).1 (Finset.mem_of_mem_erase hx)
    exact act_mem mem h
  · refine Finset.prod_induction _ (· * d = d) (fun a b ha hb => by rw [mul_assoc, hb, ha]) (one_mul d) fun x hx => ?_
    obtain ⟨h, m, rfl⟩ := (hO x).1 hx
    rw [sub_mul, zero h m, one_mul, sub_zero]

variable {H : OpenSubgroup (GalK ℚ_[ℓ])} {ι : PeriodRing ℓ → PadicAlgCl ℓ}

theorem exists_conjugate_point {d : 𝔹} (ne : d ≠ 0) (h : ∀ c ∈ fixed (H : Set (GalK ℚ_[ℓ])), c * d = ι c • d) :
    ∃ g, ∀ c ∈ fixed (H : Set (GalK ℚ_[ℓ])), ι c = value ℓ (act g c) := by
  obtain ⟨N, sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one H.isOpen H.one_mem
  obtain ⟨ε, mem, val, scalar⟩ := exists_idempotent (ℓ := ℓ) (s := (N : Set (GalK ℚ_[ℓ]))) N.mem_nhds_one
  obtain ⟨g, hg⟩ : ∃ g, act g ε * d ≠ 0 := by
    by_contra! no
    obtain ⟨c, inv, zero, one⟩ := exists_norm ⊤ (fixed_le N.mem_nhds_one mem)
    exact ne (by rw [← one d fun g _ => no g, eq_zero_of_value inv (by simpa [val] using zero 1), zero_mul])
  refine ⟨g⁻¹, fun c m => smul_left_injective 𝕜 hg ?_⟩
  have eq := congrArg (act g) (scalar (act g⁻¹ c) fun k mk => by
    simpa [act_act, mul_assoc] using congrArg (act g⁻¹) (m _ (sub (N.isNormal'.conj_mem k mk g))))
  rw [map_mul, map_smul, act_act, mul_inv_cancel, Local.Parameters.AtEll.act_one, AlgHom.one_apply] at eq
  dsimp only
  rw [← mul_smul_comm, ← h c m, ← smul_mul_assoc, ← eq]; ring

variable {n : Type} [Fintype n] {ρ : GalK ℚ_[ℓ] → Matrix n n (PadicAlgCl ℓ)} {d : n → PeriodRing ℓ}

theorem weilAction_apply (j g) (d : n → 𝔹) (a : n) : weilAction ρ j g d a = ∑ b, ρ g a b • weil j g (d b) := LinearMap.sum_apply ..

theorem weilAction_of_mem (mem : d ∈ weilDeligne ρ H.toSubgroup ι) {g} (m : g ∈ H) : weilAction ρ 0 g d = d :=
  LinearMap.eqOn_span (g := .id) (fun _ k => k.1 g m) mem

theorem mul_of_mem (mem : d ∈ weilDeligne ρ H.toSubgroup ι) (a : n) (c) (m : c ∈ fixed (H : Set (GalK ℚ_[ℓ]))) : c * d a = ι c • d a := by
  induction mem using Submodule.span_induction with
  | mem d k => exact congrFun (k.2 c m) a
  | zero => simp
  | add d d' _ _ k k' => rw [Pi.add_apply, mul_add, k, k', smul_add]
  | smul t d _ k => rw [Pi.smul_apply, mul_smul_comm, k, smul_comm]

variable (ρ H ι) in
theorem exists_free : ∃ g, ∀ d ∈ weilDeligne ρ H.toSubgroup ι, ∀ η ∈ constants ℓ, value ℓ η = 1 → (∀ a, η * act g (d a) = 0) → d = 0 := by
  by_cases! all : ∀ d ∈ weilDeligne ρ H.toSubgroup ι, d = 0
  · exact ⟨1, fun d mem _ _ _ _ => all d mem⟩
  obtain ⟨d, mem, ne⟩ := all
  obtain ⟨a, ne⟩ := Function.ne_iff.1 ne
  obtain ⟨g, point⟩ := exists_conjugate_point ne (mul_of_mem mem a)
  refine ⟨g, fun d mem η const val kills => funext fun a => ?_⟩
  obtain ⟨c, inv, zero, one⟩ := exists_norm H.toSubgroup (act_mem const g⁻¹)
  replace kills (a) : act g⁻¹ η * d a = 0 := by simpa [act_act] using congrArg (act g⁻¹) (kills a)
  rw [← one (d a), mul_of_mem mem a c inv, point c inv, zero g (by simpa [act_act]), zero_smul, Pi.zero_apply]
  intro h m
  rw [← weilAction_of_mem mem m, weilAction_apply, Finset.mul_sum]
  exact Finset.sum_eq_zero fun b _ => by rw [mul_smul_comm, weil_zero, ← map_mul, kills, map_zero, smul_zero]

end FontaineMazurTheory.Automorphy.CMFields.Above
