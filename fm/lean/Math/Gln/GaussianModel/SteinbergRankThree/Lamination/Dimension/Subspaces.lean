import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Defs
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Module.Main
import Gln.GaussianModel.SteinbergRankThree.Adic.BoundedOperators

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half MulOpposite Filter MeasureTheory

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H P' Γ' H' : Type} [Leaf P] [Leaf P']
  {M : Type*} [AddCommGroup M] [Module (Bop K)ᵐᵒᵖ M] {S : Set Site}

theorem Jets.ker_eq_iInf {J : Jets K P} (Φ : M →ₗ[(Bop K)ᵐᵒᵖ] J.Fun) : LinearMap.ker Φ = ⨅ z, LinearMap.ker (J.jetAt z ∘ₗ Φ) := by
  ext x; rw [Submodule.mem_iInf]; exact DFunLike.ext_iff (f := Φ x) (g := 0)

theorem Full.ker {J : Jets K P} (Φ : M →ₗ[(Bop K)ᵐᵒᵖ] J.Fun) : Full (LinearMap.ker Φ) := J.ker_eq_iInf Φ ▸ .iInf fun _ => .ker_op _

theorem Jets.dim_eq_zero {J : Jets K P} {A : J.Sub} : dim A = 0 ↔ A = ⊥ :=
  ⟨fun h => bot_unique ((Full.ker .id).le_of_dim_le (by simp [h]) (by simp [h])), fun h => h ▸ dim_bot⟩

variable [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H]
  [TopologicalSpace H'] [MeasureSpace H'] [Group Γ'] [MulAction Γ' P'] [MulAction Γ' H']

theorem Label.full_sections (L : Label K P Γ H) (j : Cocycle σ P Γ) : Full (L.sections j) :=
  .iInf fun _ => by simp only [LinearMap.eqLocus_eq_ker_sub]; exact .inf (.ker _) (.ker _)

namespace Label.Source

variable {L : Label K P Γ H} {j : Cocycle σ P Γ} (T : L.Source j) {L' : Label K P' Γ' H'} {j' : Cocycle σ P' Γ'} (T' : L'.Source j') {A B : L.Sub}
  {s : L.Fun} {J : Jets K P'}

theorem code_smul_sec (h : s ∈ L.sections j) : op (T.code s) • T.sec = s := T.code_apply s ▸ T.generates h

theorem proj_mul_code (h : s ∈ L.sections j) : T.proj * T.code s = T.code s := by simpa [proj] using congr(T.code $(T.code_smul_sec h))

@[simp] theorem proj_mul_proj : T.proj * T.proj = T.proj := T.proj_mul_code T.sec_mem

@[simp] theorem proj_smul_sec : op T.proj • T.sec = T.sec := T.code_smul_sec T.sec_mem

theorem span_sec : Submodule.span _ {T.sec} = L.sections j :=
  le_antisymm (by simpa using T.sec_mem) fun _ m => Submodule.mem_span_singleton.2 ⟨_, T.code_smul_sec m⟩

theorem code_injOn : Set.InjOn T.code (L.sections j) := fun _ a _ b e => by rw [← T.code_smul_sec a, e, T.code_smul_sec b]

include T in
theorem dim_ne_top : dim (L.sections j) ≠ ⊤ := T.span_sec ▸ dim_ne_top_of_fg (Submodule.fg_span_singleton _)

theorem on_code (l : T.sites ⊆ S) (h : ∀ z, (s z).On S) : (T.code s).On S := T.code_apply s ▸ .sum fun z _ => ((T.on_inv z).mono l).mul (h z)

theorem on_proj : T.proj.On T.sites := T.on_code le_rfl T.on_sec

theorem on_space : On T.sites T.space := Class.HasMap.image T.on_proj (On _).top

@[gcongr] theorem sub_mono (h : A ≤ B) : T.sub A ≤ T.sub B := by unfold sub; gcongr

@[simp] theorem sub_sections_inf (A) : T.sub (L.sections j ⊓ A) = T.sub A := by simp [sub]

theorem sub_of_le (h : A ≤ L.sections j) : T.sub A = opSpan (A.map T.code) := by simp [sub, h]

theorem sub_span (m : s ∈ L.sections j) : T.sub (Submodule.span _ {s}) = (Bop.val (T.code s)).range := by
  simp [T.sub_of_le, m, Submodule.map_span]

@[simp] theorem sub_sections : T.sub (L.sections j) = T.space := T.span_sec ▸ T.sub_span T.sec_mem

@[simp] theorem sub_top : T.sub ⊤ = T.space := by rw [← sub_sections_inf, inf_top_eq, sub_sections]

@[simp] theorem sub_bot : T.sub ⊥ = ⊥ := by simp [sub]

theorem sub_le (A) : T.sub A ≤ T.space := T.sub_top ▸ T.sub_mono le_top

@[simps] def decode : Bop K →ₗ[(Bop K)ᵐᵒᵖ] L.Fun where
  toFun a := op a • T.sec
  map_add' a b := by simp [add_smul]
  map_smul' c a := by simp [mul_smul]

theorem sub_eq (A) : T.sub A = T.space ⊓ opSpan (Submodule.comap T.decode A) := by
  rw [← sub_sections, T.sub_of_le le_rfl, ← opSpan_inf, Submodule.map_inf_eq_map_inf_comap, sub]
  congr 2; ext; simp +contextual [T.code_smul_sec]

theorem sub_inf (A B) : T.sub (A ⊓ B) = T.sub A ⊓ T.sub B := by
  simp only [sub_eq, Submodule.comap_inf, opSpan_inf, ← inf_inf_distrib_left]

theorem sub_sup (a : A ≤ L.sections j) (B) : T.sub (A ⊔ B) = T.sub A ⊔ T.sub B := by
  rw [sub, inf_comm, sup_inf_assoc_of_le B a, Submodule.map_sup, opSpan_sup, T.sub_of_le a, inf_comm, sub]

theorem sub_iSup {ι : Sort*} {A : ι → L.Sub} (h : ∀ k, A k ≤ L.sections j) : T.sub (⨆ k, A k) = ⨆ k, T.sub (A k) := by
  simp [T.sub_of_le, h, opSpan_iSup]

theorem sub_iInf {ι : Sort*} {A : ι → L.Sub} (h : ∀ k, Full (A k)) : T.sub (⨅ k, A k) = T.space ⊓ ⨅ k, T.sub (A k) := by
  simp only [sub_eq, Submodule.comap_iInf, opSpan_iInf fun k => (h k).comap T.decode]
  exact eq_of_forall_le_iff (by simp +contextual)

theorem ofReal_rk_sub (A) : ENNReal.ofReal (rk (T.sub A)) = dim (L.sections j ⊓ A) := by
  rw [sub, ← dim_eq_rk_opSpan, dim_map_eq]
  exact fun s m e => T.code_injOn m.1 (zero_mem _) (by simpa)

theorem rk_sub (A) : rk (T.sub A) = realModuleDim₂ (L.sections j ⊓ A) := by simp [realModuleDim₂, ← T.ofReal_rk_sub]

theorem rk_space : rk T.space = realModuleDim₂ (L.sections j) := by simpa using T.rk_sub ⊤

theorem excess_sub_ker_eq_rdim_map (A) (Φ : L.Fun →ₗ[(Bop K)ᵐᵒᵖ] M) : exc (T.sub A) (T.sub (LinearMap.ker Φ)) = realModuleDim₂ ((L.sections j ⊓ A).map Φ) := by
  rw [excess_eq_rank_sub_rank_inf₂, ← sub_inf, rk_sub, rk_sub, ← realModuleDim_map_add_ker (dim_ne_top_of_le T.dim_ne_top inf_le_left) Φ, inf_assoc, add_sub_cancel_right]

theorem excess_sub_eq_realModuleDim (A B) : exc (T.sub A) (T.sub B) = realModuleDim₂ ((L.sections j ⊓ A).map B.mkQ) := by simpa using T.excess_sub_ker_eq_rdim_map A B.mkQ

theorem sub_le_sub_iff : T.sub A ≤ T.sub B ↔ Almost (L.sections j ⊓ A) B := by
  rw [← excess_eq_zero₂, excess_sub_eq_realModuleDim, realModuleDim₂, ENNReal.toReal_eq_zero_iff, or_iff_left (dim_map_ne_top (dim_ne_top_of_le T.dim_ne_top inf_le_left) _), Almost]

theorem sub_le_sub_iff_of_full (h : Full B) : T.sub A ≤ T.sub B ↔ L.sections j ⊓ A ≤ B := T.sub_le_sub_iff.trans ⟨(h ·), .of_le⟩

theorem mem_iff (h : Full A) (m : s ∈ L.sections j) : s ∈ A ↔ (Bop.val (T.code s)).range ≤ T.sub A := by
  rw [← T.sub_span m, T.sub_le_sub_iff_of_full h]; simp [m]

theorem sub_ker_op (f : L.Fun →ₗ[(Bop K)ᵐᵒᵖ] Bop K) : T.sub (LinearMap.ker f) = T.space ⊓ (Bop.val (f T.sec)).ker := by
  rw [sub_eq, LinearMap.ker, ← Submodule.comap_comp, opSpan_comap]; simp

theorem sub_ker (Φ : L.Fun →ₗ[(Bop K)ᵐᵒᵖ] J.Fun) : T.sub (LinearMap.ker Φ) = T.space ⊓ ⨅ z, (Bop.val (Φ T.sec z)).ker := by
  rw [J.ker_eq_iInf, T.sub_iInf fun _ => .ker_op _]
  exact eq_of_forall_le_iff (by simp +contextual [sub_ker_op])

theorem on_sub_ker {Φ : L.Fun →ₗ[(Bop K)ᵐᵒᵖ] J.Fun} (h : ∀ z, (Φ T.sec z).On T.sites) : On T.sites (T.sub (LinearMap.ker Φ)) :=
  T.sub_ker Φ ▸ (On _).inf T.on_space (on_iInf fun z => Class.HasMap.preimage (h z) (On _).bot)

theorem on_sub_iInf {ι : Sort*} {A : ι → L.Sub} (h : ∀ k, Full (A k)) (o : ∀ k, On T.sites (T.sub (A k))) : On T.sites (T.sub (⨅ k, A k)) :=
  T.sub_iInf h ▸ (On _).inf T.on_space (on_iInf o)

theorem code_map (Φ : L.Fun →ₗ[(Bop K)ᵐᵒᵖ] L'.Fun) (m : s ∈ L.sections j) : T'.code (Φ s) = T'.code (Φ T.sec) * T.code s := by
  simpa using congr(T'.code (Φ $(T.code_smul_sec m))).symm

theorem map_mem {Φ : L.Fun →ₗ[(Bop K)ᵐᵒᵖ] M} {B : Submodule (Bop K)ᵐᵒᵖ M} (h : Φ T.sec ∈ B) (m : s ∈ L.sections j) : Φ s ∈ B := by
  rw [← T.code_smul_sec m, map_smul]; exact B.smul_mem _ h

theorem sub_map {Φ : L.Fun →ₗ[(Bop K)ᵐᵒᵖ] L'.Fun} (h : Φ T.sec ∈ L'.sections j') (a : A ≤ L.sections j) :
    T'.sub (A.map Φ) = (Bop.val (T'.code (Φ T.sec))).image (T.sub A) := by
  rw [T.sub_of_le a, T'.sub_of_le (Submodule.map_le_iff_le_comap.2 fun _ m => T.map_mem h (a m))]
  convert opSpan_map (T'.code ∘ₗ Φ ∘ₗ T.decode) (A.map T.code) using 2
  · simp only [← Submodule.map_comp]
    exact SetLike.coe_injective (Set.image_congr fun s m => by simp [T.code_map T' Φ (a m)])
  · simp

theorem sub_comap {Φ : L.Fun →ₗ[(Bop K)ᵐᵒᵖ] L'.Fun} (h : Φ T.sec ∈ L'.sections j') (B : L'.Sub) :
    T.sub (B.comap Φ) = T.space ⊓ (Bop.val (T'.code (Φ T.sec))).preimage (T'.sub B) := by
  rw [sub_eq, sub]; congr 1
  convert opSpan_comap (T'.code ∘ₗ Φ ∘ₗ T.decode) ((L'.sections j' ⊓ B).map T'.code) using 2
  · ext a
    have m : Φ (T.decode a) ∈ L'.sections j' := T.map_mem h (Submodule.smul_mem _ _ T.sec_mem)
    exact ⟨fun k => ⟨_, ⟨m, k⟩, rfl⟩, fun ⟨s, k, e⟩ => show Φ _ ∈ B from T'.code_injOn k.1 m e ▸ k.2⟩
  · simp

end Label.Source

end SteinbergRankThree.Lam
