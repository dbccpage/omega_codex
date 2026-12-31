import Gln.GaussianModel.QuaternionForms.WeilGroup.Defs

namespace QuaternionForms.Weil
open Subgroup Local Filter Topology
open scoped commutatorElement
variable {D : Type} [Group D] {R : ℝ → Subgroup D} {size : D → ℝ} {A H J K : Subgroup D} {θ : D} {N : ℝ}

theorem cen_mono (h : Centralises θ J K) (a : H ≤ J) (b : K ≤ A) : Centralises θ H A := fun _ m => b (h _ (a m))

theorem cen_inf (h : Centralises θ J K) (k : Centralises θ J A) : Centralises θ J (K ⊓ A) := fun a m => ⟨h a m, k a m⟩

theorem cen_self (n : θ ∈ normalizer (J : Set D)) : Centralises θ J J := fun _ m => mul_mem (conj_mem n m) (inv_mem m)

theorem cen_between (h : Centralises θ J K) (n : θ ∈ normalizer (J : Set D)) (a : K ⊓ J ≤ H) (b : H ≤ J) : θ ∈ normalizer (H : Set D) := by
  have (g) (m : g ∈ J) : g ∈ H ↔ θ * g * θ⁻¹ ∈ H := by
    rw [← H.mul_mem_cancel_left (a (cen_inf h (cen_self n) g m))]; simp [commutatorElement_def]
  exact mem_normalizer_iff.2 fun g => ⟨fun m => (this g (b m)).1 m, fun m => (this g ((mem_normalizer_iff.1 n g).2 (b m))).2 m⟩

theorem normal_inf (a : J ≤ normalizer (H : Set D)) (b : J ≤ normalizer (K : Set D)) : J ≤ normalizer ((H ⊓ K : Subgroup D) : Set D) :=
  (le_inf a b).trans inf_normalizer_le_normalizer_inf

def Abelian (J K : Subgroup D) : Prop := ∀ a ∈ J, Centralises a J K

theorem Abelian.mono (h : Abelian J K) (a : H ≤ J) (b : K ≤ A) : Abelian H A := fun _ m => cen_mono (h _ (a m)) a b

theorem Abelian.normal (h : Abelian J K) (le : K ≤ J) : J ≤ normalizer (K : Set D) := fun a m =>
  cen_between (h a m) (le_normalizer m) inf_le_left le

variable [TopologicalSpace D] [IsTopologicalGroup D] (st : Stepanov R size) (h : IsFiltration R) (large : 10 ^ 4 ≤ N)
include st h large

theorem Stepanov.order {k : ℕ} (l : 3 * N / 2 < k) : ∀ᶠ ε in 𝓝 0, ∀ J ≤ R 0, IsOpen (J : Set D) → ∀ K : Subgroup D, IsOpen (K : Set D) →
    J ≤ normalizer (K : Set D) → ∀ θ ∈ normalizer (J : Set D), Centralises θ J K → size θ = N → K.relIndex J = k →
      ∀ r ≥ 1, (∀ g ∈ J, ∃ a ∈ up R J r, a⁻¹ * g ∈ K) → ¬up R J (r + ε) ≤ K := by
  let : TopologicalSpace (Equiv.Perm (Fin k)) := ⊥
  have : DiscreteTopology (Equiv.Perm (Fin k)) := ⟨rfl⟩
  choose ε pos H using fun G : {G : Subgroup (Equiv.Perm (Fin k)) // Nat.card G = k} => st N large G.1 fun _ => by rwa [G.2]
  filter_upwards [eventually_all.2 fun G => eventually_lt_nhds (pos G)] with δ small J le o K o' n θ t c e i r one onto triv
  have : (K.subgroupOf J).Normal := normal_subgroupOf_of_le_normalizer n
  have : Finite (J ⧸ K.subgroupOf J) := Nat.finite_of_card_ne_zero (i.trans_ne (by rintro rfl; norm_num at l large; linarith))
  let χ := (Finite.equivFinOfCardEq i).permCongrHom.toMonoidHom.comp (MulAction.toPermHom J (J ⧸ K.subgroupOf J))
  have ker : χ.rangeRestrict.ker = K.subgroupOf J := by
    rw [MonoidHom.ker_rangeRestrict, MonoidHom.ker_comp_of_injective _ _ (MulEquiv.injective _), ← normalCore_eq_ker, normalCore_eq_self]
  have eq (a b : J) (m : (b : D)⁻¹ * a ∈ K) : χ.rangeRestrict a = χ.rangeRestrict b := by rwa [MonoidHom.eq_iff, ker]
  refine H ⟨χ.range, by rwa [← index_ker, ← MonoidHom.ker_rangeRestrict, ker]⟩ J le o χ.rangeRestrict ?_ θ t e (fun a b z => ?_) r one ?_ ?_
  · refine continuous_of_continuousAt_one _ (tendsto_nhds_of_eventually_eq ?_)
    filter_upwards [(subgroupOf_isOpen J K o').mem_nhds (one_mem _)] with a m using eq _ _ (by simpa [mem_subgroupOf] using m)
  · rw [← mul_inv_eq_one, ← map_inv, ← map_mul, ← MonoidHom.mem_ker, ker]
    simpa [mem_subgroupOf, z, commutatorElement_def] using c a a.2
  · refine eq_top_iff.2 (χ.rangeRestrict_surjective.forall.2 fun g _ => ?_)
    obtain ⟨a, m, k⟩ := onto g g.2
    exact ⟨⟨a, m.1⟩, m, (eq _ _ k).symm⟩
  · exact le_trans (comap_mono (((h.up o le).anti (add_le_add le_rfl (small _).le)).trans triv)) ker.ge

theorem Stepanov.finite (m : ℕ) : ∃ ε > 0, ∀ J ≤ R 0, IsOpen (J : Set D) → ∀ K : Subgroup D, IsOpen (K : Set D) → J ≤ normalizer (K : Set D) →
    ∀ θ ∈ normalizer (J : Set D), Centralises θ J K → size θ = N → K.relIndex J ≤ m →
      ∀ r ≥ 1, up R J (r + ε) ≤ K → K.relIndex (up R J r) ≤ 3 * N / 2 := by
  have ev := (Set.finite_Iic m).eventually_all.2 fun k _ => eventually_imp_distrib_left.2 (st.order h large (k := k))
  obtain ⟨ε, pos, H⟩ := (((continuous_mul_const (m : ℝ)).tendsto' 0 0 (by simp)).eventually ev).exists_gt
  refine ⟨ε, pos, fun J le o K o' n θ t c e i r one triv => not_lt.1 fun big => ?_⟩
  have f := h.up o le
  let A := up R J r ⊔ K ⊓ J
  have la : A ≤ J := sup_le up_le inf_le_right
  have oa : IsOpen (A : Set D) := isOpen_mono le_sup_right (o'.inter o)
  have z := h.up_zero o le
  have ne : K.relIndex J ≠ 0 := z ▸ f.index_ne o' 0
  have onto (g) (m : g ∈ A) : ∃ a ∈ up R J r, a⁻¹ * g ∈ K := by
    obtain ⟨a, x, b, y, rfl⟩ := (f.mem_sup (inf_le_right.trans z.ge)).1 m
    exact ⟨a, x, by simpa using y.1⟩
  have up' (s) : up R A (psi (up R J) A s) = A ⊓ up R J s := by rw [← h.up_up o le oa la, f.up_psi oa]
  refine H _ ((relIndex_le_of_le_right up_le ne).trans i) big A (la.trans le) oa K o' (la.trans n) θ (cen_between c t le_sup_right la)
    (cen_mono c la le_rfl) e (relIndex_eq_of_cosets le_sup_left onto).symm (psi (up R J) A r) (one.trans (f.le_psi oa (by linarith)))
    (by rwa [up', inf_eq_right.2 le_sup_left]) (((h.up oa (la.trans le)).anti ?_).trans ((up' _).trans_le (inf_le_right.trans triv)))
  have a := f.psi_sub_le oa (le_add_of_nonneg_right pos.le : r ≤ r + ε)
  have b : A.relIndex J ≤ m := (relIndex_le_of_le_left le_sup_right (by rwa [inf_relIndex_right])).trans (by rwa [inf_relIndex_right])
  grw [z, add_sub_cancel_left, b] at a; linarith

end QuaternionForms.Weil
