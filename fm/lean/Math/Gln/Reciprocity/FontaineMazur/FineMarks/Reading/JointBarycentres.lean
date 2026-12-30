import Gln.Reciprocity.FontaineMazur.FineMarks.Reading.TriangularMaps
import Gln.Reciprocity.FontaineMazur.FineMarks.ApproximateSubgroup.BarycentreGroups

noncomputable section

open Function Set FontaineMazurTheory.Traces

namespace FontaineMazurTheory.Fine.Elements

open Scale

variable {I : Type*} {S : Scale I} {M : I → Model} {β : ∀ i, (M i).Pairing} [∀ i, (β i).IsLocal] (E : Elements S β)
  {m : S.Marked M} {A₁ A₂ R₁ R₂ : I → Type} [∀ i, AddCommGroup (A₁ i)] [∀ i, AddCommGroup (A₂ i)]
  [∀ i, AddCommGroup (R₁ i)] [∀ i, AddCommGroup (R₂ i)] [∀ i, Finite (A₁ i)] [∀ i, Finite (A₂ i)] [∀ i, Finite (R₁ i)]
  [∀ i, Finite (R₂ i)] [S.Moderate A₁] [S.Moderate A₂] [S.Moderate R₁] [S.Moderate R₂]

theorem almostHomMap_prodMap {f : ∀ i, A₁ i → A₂ i} {g : ∀ i, R₁ i → R₂ i} (hf : S.IsAlmostHom f) (hg : S.IsAlmostHom g) (x y) :
    E.inducedElementHom (fun i (a : A₁ i × R₁ i) => (f i a.1, g i a.2)) (E.pair x y) = E.pair (E.inducedElementHom f x) (E.inducedElementHom g y) := by
  rw [E.almostHomMap_prod (hf.comp isAlmostHom_fst) (hg.comp isAlmostHom_snd), ← E.inducedElementHom_comp hf isAlmostHom_fst,
    ← E.inducedElementHom_comp hg isAlmostHom_snd]
  simp

variable {E} in
theorem pair_mem_of_arrow {f : ∀ i, A₁ i → A₂ i} {g : ∀ i, R₁ i → R₂ i} (hf : S.IsAlmostHom f) (hg : S.IsAlmostHom g)
    {Z W} [S.IsCrudeSubgroup₂ Z] [S.IsCrudeSubgroup₂ W] (a : S.Arrow (fun i (a : A₁ i × R₁ i) => (f i a.1, g i a.2)) Z W) {x y}
    (mem : E.pair x y ∈ E.group Z) : E.pair (E.inducedElementHom f x) (E.inducedElementHom g y) ∈ E.group W :=
  E.almostHomMap_prodMap hf hg x y ▸ a.inducedElementHom_mem_group (hf.prodMap hg) mem

variable [BoundedPrimes A₁] [BoundedPrimes A₂] [BoundedPrimes R₁] [BoundedPrimes R₂]
  {Z₁ : ∀ i, (M i).Point (A₁ i × R₁ i)} {Z₂ : ∀ i, (M i).Point (A₂ i × R₂ i)} {Y : ∀ i, (M i).Point (A₂ i)}
  [S.IsCrudeSubgroup₂ Z₁] [S.IsCrudeSubgroup₂ Z₂] [S.IsCrudeSubgroup₂ Y] {c₁ : ∀ i p, (M i).Place p → R₁ i → R₁ i}
  {c₂ : ∀ i p, (M i).Place p → R₂ i → R₂ i} {low : ∀ i, R₁ i → R₂ i} {top : ∀ i, R₂ i → R₁ i}
  {red : ∀ i, A₂ i →+ A₁ i} {j : ∀ i, A₁ i →+ A₂ i} {up : ∀ i, R₁ i →+ R₂ i} {down : ∀ i, R₂ i →+ R₁ i}

variable (m c₁ c₂ low top up down) in
structure Halves : Prop where
  hom_low : S.IsAlmostHom low
  hom_top : S.IsAlmostHom top
  down_low : ∀ i z, down i (low i z) = z
  top_up : ∀ i z, top i (up i z) = z
  hom₁ : ∀ x : m.Choice, S.IsAlmostHom fun i => c₁ i _ (x.v i)
  hom₂ : ∀ x : m.Choice, S.IsAlmostHom fun i => c₂ i _ (x.v i)
  close_low : ∀ x : m.Choice, S.Close (fun i z => low i (c₁ i _ (x.v i) z)) fun i z => c₂ i _ (x.v i) (low i z)
  close_top : ∀ x : m.Choice, S.Close (fun i z => top i (c₂ i _ (x.v i) z)) fun i z => c₁ i _ (x.v i) (top i z)

variable {E} (H : Halves m c₁ c₂ low top up down)
include H

theorem Halves.form {ψ₁ : ∀ i p, (M i).Place p → R₁ i →+ A₁ i} {ψ₂ : ∀ i p, (M i).Place p → R₂ i →+ A₂ i}
    (h₁ : m.IsLower Z₁ fun i p v => range fun a => (ψ₁ i p v a, c₁ i p v a))
    (h₂ : m.IsLower Z₂ fun i p v => range fun a => (ψ₂ i p v a, c₂ i p v a))
    (hY : m.IsLower Y fun i p v => range fun a => ψ₂ i p v (low i a)) (inj : ∀ i p v, Injective (ψ₂ i p v))
    (red_ψ : ∀ i p v a, red i (ψ₂ i p v a) = ψ₁ i p v (down i a)) (j_ψ : ∀ i p v a, j i (ψ₁ i p v a) = ψ₂ i p v (up i a))
    {l₁ : E.El A₁ →+ E.El R₁} {l₂ : E.El A₂ →+ E.El R₂} (g₁ : ∀ x r, E.pair x r ∈ E.group Z₁ ↔ l₁ x = r)
    (g₂ : ∀ x r, E.pair x r ∈ E.group Z₂ ↔ l₂ x = r) :
    ∀ x ∈ E.group Y, l₂ x = E.inducedElementHom low (l₁ (E.map red x)) ∧ E.inducedElementHom top (l₂ (E.map j (E.map red x))) = l₁ (E.map red x) := by
  obtain ⟨J, h⟩ := m.exists_isLower (fun i p v => range fun a => (ψ₂ i p v (low i a), c₂ i p v (up i a))) fun x =>
    (((isAlmostHom _).comp H.hom_low).prod ((H.hom₂ x).comp (isAlmostHom up))).isApprox_range
  have close (x : m.Choice) := (H.close_top x).comp fun i => up i
  simp only [H.top_up] at close
  have jred := isAlmostHom (S := S) fun i => (j i).comp (red i)
  have a₀ := h.arrow hY isAlmostHom_fst fun x => maps_range_range (fun _ a => a) .rfl
  have a₁ := h.arrow h₁ ((isAlmostHom red).prodMap H.hom_top) fun x =>
    maps_range_range (fun _ a => a) (.prod (close_of_eq (by simp [red_ψ, H.down_low])) (close x))
  have a₂ := h.arrow h₂ (isAlmostHom_id.prodMap (H.hom_low.comp H.hom_top)) fun x =>
    maps_range_range low (Close.rfl.prod ((H.hom_low.close (close x)).trans (H.close_low x)))
  have a₃ := h.arrow h₂ (jred.prodMap isAlmostHom_id) fun x =>
    maps_range_range (fun i => up i) (close_of_eq (by simp [red_ψ, j_ψ, H.down_low]))
  have := h.isCrudeSubgroup (a₀.prod a₃) inferInstance (fun i => .prodMap (.id _) (.snd _ _)) fun _ _ => rfl
  have last {x r} (mem : E.pair x r ∈ E.group J) : l₂ (E.map j (E.map red x)) = r := by
    simpa only [g₂, almostHomMap_hom_eq_map, comp_map, inducedElementHom_id] using pair_mem_of_arrow jred isAlmostHom_id a₃ mem
  have line i p v := (inj i p v).comp (LeftInverse.injective (H.down_low i))
  intro x hx
  obtain ⟨z, mem, rfl⟩ := E.surjOn_of_injOn (E.group J) (E.group Y) E.fst (fun _ => E.map_mem_group _ a₀)
    (E.forall_pair.2 fun x r mem e => by rw [fst_pair] at e; simp [← last mem, e])
    (by rw [hY.dim_group E fun i p _ => line i p, h.dim_group E fun i p _ v _ _ e => line i p v (congrArg Prod.fst e)]) x hx
  obtain ⟨x, r, rfl⟩ := E.exists_eq_pair z
  have first := (g₁ ..).1 (pair_mem_of_arrow (isAlmostHom red) H.hom_top a₁ mem)
  have second := (g₂ ..).1 (pair_mem_of_arrow isAlmostHom_id (H.hom_low.comp H.hom_top) a₂ mem)
  rw [almostHomMap_hom_eq_map] at first
  rw [inducedElementHom_id, ← E.inducedElementHom_comp H.hom_low H.hom_top] at second
  simp [first, second, last mem]

variable {e₁ : ∀ i p, (M i).Place p → A₁ i →+ R₁ i} {e₂ : ∀ i p, (M i).Place p → A₂ i →+ R₂ i}
  (h₁ : m.IsUpper Z₁ fun i p v => almostKer fun x : A₁ i × R₁ i => e₁ i p v x.1 - c₁ i p v x.2)
  (h₂ : m.IsUpper Z₂ fun i p v => almostKer fun x : A₂ i × R₂ i => e₂ i p v x.1 - c₂ i p v x.2)
  {u₁ : E.El R₁ →+ E.El A₁} {u₂ : E.El R₂ →+ E.El A₂} (g₁ : ∀ x z, E.pair x z ∈ E.group Z₁ ↔ u₁ z = x)
  (g₂ : ∀ x z, E.pair x z ∈ E.group Z₂ ↔ u₂ z = x) (onto : ∀ i p v, Surjective (e₁ i p v))

omit H in
theorem surjective_sub {A R D : Type} [Zero R] [AddCommGroup D] {e : A → D} (h : Surjective e) (c : R → D) :
    Surjective fun x : A × R => e x.1 - c x.2 := fun y => let ⟨x, e⟩ := h (y + c 0); ⟨(x, 0), by simp [e]⟩

omit H in
theorem isAlmostHom_sub {A R D : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (R i)] [∀ i, AddCommGroup (D i)]
    {e : ∀ i, A i → D i} {c : ∀ i, R i → D i} (he : S.IsAlmostHom e) (hc : S.IsAlmostHom c) :
    S.IsAlmostHom fun i (x : A i × R i) => e i x.1 - c i x.2 := (he.comp isAlmostHom_fst).sub (hc.comp isAlmostHom_snd)

include h₁ h₂ g₁ g₂ onto

theorem Halves.first (hY : m.IsUpper Y fun i p v => almostKer fun f => top i (e₂ i p v f))
    (e_j : ∀ i p v f, e₂ i p v (j i f) = up i (e₁ i p v f)) (z) : u₂ z - E.map j (u₁ (E.inducedElementHom top z)) ∈ E.group Y := by
  have k₀ (x : m.Choice) := H.hom_top.comp (isAlmostHom fun i => e₂ i _ (x.v i))
  have k x := isAlmostHom_sub (k₀ x) (H.hom₁ x)
  obtain ⟨J, h⟩ := m.exists_isUpper (fun i p v => almostKer fun x : A₂ i × R₁ i => top i (e₂ i p v x.1) - c₁ i p v x.2)
    fun x => (k x).isApprox_ker
  have a₀ := hY.arrow h (isAlmostHom fun _ => .inl _ _) fun x =>
    maps_ker_ker (k₀ x) (k x) (fun i y => y - c₁ i _ (x.v i) 0) .rfl
  have a₁ := h₁.arrow h ((isAlmostHom j).prodMap isAlmostHom_id) fun x =>
    maps_ker_ker (isAlmostHom_sub (isAlmostHom _) (H.hom₁ x)) (k x) (fun _ y => y) (close_of_eq (by simp [e_j, H.top_up]))
  have a₂ := h₂.arrow h (isAlmostHom_id.prodMap H.hom_top) fun x =>
    maps_ker_ker (isAlmostHom_sub (isAlmostHom _) (H.hom₂ x)) (k x) top
      ((H.hom_top.map_sub _ _).trans (Close.rfl.sub ((H.close_top x).comp _))).symm
  have := h.isCrudeSubgroup (f := fun i => (AddMonoidHom.inl (A₂ i) (R₁ i)).coprod ((j i).prodMap (.id (R₁ i))))
    (a₀.fst.add a₁.snd) inferInstance fun i x => ⟨(x.1, 0, x.2), by simp⟩
  have mem z : E.pair (E.map j (u₁ z)) z ∈ E.group J := by
    simpa using pair_mem_of_arrow (isAlmostHom j) isAlmostHom_id a₁ ((g₁ _ z).2 rfl)
  have surj i p v : Surjective fun f => top i (e₂ i p v f) := fun y =>
    let ⟨f, e⟩ := onto i p v y; ⟨j i f, by simp [e_j, H.top_up, e]⟩
  refine E.sub_mem_of_dim_le (E.group J) (E.group Y) ?_ (fun y hy => by simpa using E.map_mem_group _ a₀ hy)
    (fun z => ⟨_, mem z⟩) (by simpa using pair_mem_of_arrow isAlmostHom_id H.hom_top a₂ ((g₂ _ z).2 rfl)) (mem _)
  rw [h.dim_group E k fun i p _ v => surjective_sub (surj i p v) _, hY.dim_group E k₀ fun i p _ => surj i p, entropy_prod]
  linarith

theorem Halves.last (surj : ∀ i, Surjective (red i)) (e_red : ∀ i p v f, e₁ i p v (red i f) = down i (e₂ i p v f)) (z) :
    E.map red (u₂ (E.inducedElementHom low z)) = u₁ z := by
  have k₀ (x : m.Choice) := isAlmostHom (S := S) fun i => e₁ i _ (x.v i)
  have k₁ x := isAlmostHom_sub (k₀ x) (H.hom₁ x)
  have k x := isAlmostHom_sub (k₀ x) ((isAlmostHom down).comp (H.hom₂ x))
  obtain ⟨J, h⟩ := m.exists_isUpper (fun i p v => almostKer fun x : A₁ i × R₂ i => e₁ i p v x.1 - down i (c₂ i p v x.2))
    fun x => (k x).isApprox_ker
  have a₁ := h₁.arrow h (isAlmostHom_id.prodMap H.hom_low) fun x => maps_ker_ker (k₁ x) (k x) (fun _ y => y)
    (Close.rfl.sub (by
      simpa only [H.down_low] using ((isAlmostHom down).close (H.close_low x)).symm.comp fun i (y : A₁ i × _) => y.2))
  have a₂ := h₂.arrow h ((isAlmostHom red).prodMap isAlmostHom_id) fun x =>
    maps_ker_ker (isAlmostHom_sub (isAlmostHom _) (H.hom₂ x)) (k x) (fun i => down i) (close_of_eq (by simp [e_red]))
  have := h.isCrudeSubgroup (f := fun i => (red i).prodMap (.id _)) a₂ inferInstance fun i => (surj i).prodMap surjective_id
  have mem z : E.pair (E.map red (u₂ z)) z ∈ E.group J := by
    simpa using pair_mem_of_arrow (isAlmostHom red) isAlmostHom_id a₂ ((g₂ _ z).2 rfl)
  refine sub_eq_zero.1 (E.sub_mem_of_dim_le (E.group J) ⊥ ?_ (by simp) (fun z => ⟨_, mem z⟩) (mem _)
    (by simpa using pair_mem_of_arrow isAlmostHom_id H.hom_low a₁ ((g₁ _ z).2 rfl)))
  have graph := E.dim_le_of_injOn (E.group Z₁) ⊤ E.snd (by simp) (E.forall_pair.2 fun x z mem e => by
    rw [snd_pair] at e; simp [← (g₁ ..).1 mem, e])
  rw [h₁.dim_group E k₁ fun i p _ v => surjective_sub (onto i p v) _, entropy_prod, dim_top] at graph
  rw [h.dim_group E k fun i p _ v => surjective_sub (onto i p v) fun z => down i (c₂ i p v z), entropy_prod, dim_bot]
  linarith

end FontaineMazurTheory.Fine.Elements
