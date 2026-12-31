import Gln.GaussianModel.Ramanujan.Variety.Koszul.Complex
import Gln.GaussianModel.Ramanujan.Pairing.TotalModule
import Gln.GaussianModel.QuaternionForms.Length.Gauge

set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Robustness.Link

open QuaternionForms RamanujanBound RamanujanBound.Pairing Finset Submodule
open scoped ENNReal

noncomputable section

variable {Λ : Type} [Ring Λ] (ℓ : Gauge Λ)

section

variable {V W : Type} [AddCommGroup V] [Module Λ V] [AddCommGroup W] [Module Λ W] {U Z : Submodule Λ V} {U' Z' : Submodule Λ W}

theorem gauge_le (f : V →ₗ[Λ] W) (h : ∀ x ∈ U, f x ∈ U' ∧ (f x ∈ Z' → x ∈ Z)) : ℓ U Z ≤ ℓ U' Z' := by
  grw [← ℓ.mono_left (map_le_iff_le_comap.2 fun x m => (h x m).1 : U.map f ≤ U'), ℓ.map_left, ← ℓ.self_inf U (.comap ..)]
  exact ℓ.anti_right fun x m => (h x m.1).2 m.2

def homology (D : V →ₗ[Λ] V) (U : Submodule Λ V) : ℝ≥0∞ := ℓ (U ⊓ D.ker) (U.map D)

theorem homology_map {D : V →ₗ[Λ] V} {E : W →ₗ[Λ] W} (f : V →ₗ[Λ] W) (keeps : ∀ v ∈ U, D v ∈ U) (inj : ∀ v ∈ U, f v = 0 → v = 0) (comm : ∀ v, f (D v) = E (f v)) :
    homology ℓ D U = homology ℓ E (U.map f) := by
  refine le_antisymm (gauge_le ℓ f fun v ⟨m, (z : D v = 0)⟩ => ⟨⟨⟨v, m, rfl⟩, by simp [← comm, z]⟩, ?_⟩) (le_trans (ℓ.mono ?_ ?_) (ℓ.map_le f ..))
  · rintro ⟨_, ⟨w, k, rfl⟩, e⟩; exact ⟨w, k, sub_eq_zero.1 (inj _ (U.sub_mem (keeps w k) m) (by simp [comm, e]))⟩
  · rintro _ ⟨⟨v, m, rfl⟩, z⟩; exact ⟨v, ⟨m, inj _ (keeps v m) ((comm v).trans z)⟩, rfl⟩
  · rintro _ ⟨_, ⟨v, m, rfl⟩, rfl⟩; exact ⟨_, ⟨v, m, rfl⟩, (comm v).symm⟩

end

variable {G B 𝓢 σ τ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike 𝓢 B] [AddSubgroupClass 𝓢 B] {𝒜 : G → 𝓢} [GradedRing 𝒜] (M : GrMod 𝒜 (ModuleCat.{0} Λ))
  [LinearOrder σ] [LinearOrder τ] (x : σ → Subring.center B) (e : σ → G) {S S' : Finset σ} {a b g : G} {i : σ} {s : B}

def diff : Module.End Λ (Finset σ → Tot M) := ⟨(Koszul.d x).toAddHom, fun c v => funext fun T => by simp [Koszul.d_apply, Finset.smul_sum, smul_comm c]⟩

abbrev wedge (i : σ) := diff M (Pi.single i (1 : Subring.center B))

abbrev part (S : Finset σ) := diff M fun i => if i ∈ S then x i else 0

def contract (i : σ) : Module.End Λ (Finset σ → Tot M) :=
  ⟨⟨Koszul.contract i, fun _ _ => funext fun T => by simp [Koszul.contract]; split <;> simp⟩, fun c _ => funext fun T => by simp [Koszul.contract, smul_comm c]⟩

def chains (S : Finset σ) (a : G) : Submodule Λ (Finset σ → Tot M) := .pi .univ fun T => if T ⊆ S then (Tot.of M (a + ∑ i ∈ T, e i)).range else ⊥

abbrev cycles (S a) := chains M e S a ⊓ (part M x S).ker

abbrev bounds (S a) := (chains M e S a).map (part M x S)

abbrev hom (S a) := homology ℓ (part M x S) (chains M e S a)

def killed (S : Finset σ) (a b : G) (s : B) : ℝ≥0∞ := ℓ (cycles M x e S a ⊓ (bounds M x e S b).comap (DistribSMul.toLinearMap Λ _ s)) (bounds M x e S a)

variable {M x e} {u v w : Finset σ → Tot M}

theorem diff_apply (T) : diff M x v T = ∑ i ∈ T, Koszul.sign i T • x i • v (T.erase i) := rfl

@[simp] theorem diff_diff : diff M x (diff M x v) = 0 := Koszul.d_d ..

theorem diff_add (y) : diff M (x + y) v = diff M x v + diff M y v := funext fun _ => by simp [diff_apply, add_smul, sum_add_distrib]

@[simp] theorem diff_smul : diff M x (s • v) = s • diff M x v := funext fun _ => by simp [diff_apply, Finset.smul_sum, smul_comm s]

theorem diff_comm (y) : diff M x (diff M y v) = -diff M y (diff M x v) := eq_neg_of_add_eq_zero_left <| by
  have := diff_diff (x := x + y) (v := v)
  rwa [diff_add, diff_add, map_add, map_add, diff_diff, diff_diff, zero_add, add_zero] at this

theorem wedge_apply (T) : wedge M i v T = if i ∈ T then Koszul.sign i T • v (T.erase i) else 0 := by simp [diff_apply, Pi.single_apply]

theorem part_insert (n : i ∉ S) : part M x (insert i S) v = part M x S v + (x i).1 • wedge M i v := by
  rw [part, show (fun j => if j ∈ insert i S then x j else 0) = (fun j => if j ∈ S then x j else 0) + Pi.single i (x i) from funext fun j => by
    by_cases h : j = i <;> simp [h, n], diff_add]
  exact congrArg _ (funext fun T => by simp [diff_apply, Pi.single_apply, smul_comm (x i).1]; rfl)

theorem diff_contract : diff M x (contract M i v) + contract M i (diff M x v) = (x i).1 • v := funext (Koszul.d_contract x i v)

theorem mem_chains : v ∈ chains M e S a ↔ ∀ T, v T ∈ (Tot.of M (a + ∑ i ∈ T, e i)).range ∧ (¬T ⊆ S → v T = 0) :=
  forall_congr' fun T => by by_cases h : T ⊆ S <;> simp +contextual [h]

theorem smul_mem_chains (m : s ∈ 𝒜 g) (h : v ∈ chains M e S a) : s • v ∈ chains M e S (a + g) :=
  mem_chains.2 fun T => (mem_chains.1 h T).imp (Tot.smul_mem m · (by abel)) fun k n => by simp [k n]

theorem wedge_mem (h : v ∈ chains M e S (a + e i)) : wedge M i v ∈ chains M e (insert i S) a := mem_chains.2 fun T => by
  rw [wedge_apply]; split_ifs with m; swap; simp
  rw [← add_sum_erase _ _ m, ← add_assoc, subset_insert_iff]
  exact (mem_chains.1 h _).imp (zsmul_mem · _) fun k n => by simp [k n]

theorem contract_mem (h : v ∈ chains M e (insert i S) a) : contract M i v ∈ chains M e S (a + e i) := mem_chains.2 fun T => by
  change ite .. ∈ _ ∧ (_ → ite .. = _); split_ifs with m; simp
  rw [add_assoc, ← sum_insert m, ← insert_subset_insert_iff m]
  exact (mem_chains.1 h _).imp (zsmul_mem · _) fun k n => by simp [k n]

theorem contract_eq_zero (n : i ∉ S) (h : v ∈ chains M e S a) : contract M i v = 0 :=
  funext fun T => show ite .. = _ by simp [(mem_chains.1 h (insert i T)).2 (by grind)]

theorem contract_wedge (n : i ∉ S) (h : u ∈ chains M e S a) (k : v ∈ chains M e S b) : contract M i (u + wedge M i v) = v ∧ contract M i (wedge M i (u + wedge M i v)) = u := by
  have {v a} (h : v ∈ chains M e S a) : contract M i (wedge M i v) = v := by simpa [contract_eq_zero n h] using diff_contract (x := Pi.single i 1) (i := i) (v := v)
  simp [this h, this k, contract_eq_zero n h]

theorem mem_insert_iff : w ∈ chains M e (insert i S) a ↔ ∃ u ∈ chains M e S a, ∃ v ∈ chains M e S (a + e i), u + wedge M i v = w :=
  ⟨fun h => ⟨contract M i (wedge M i w), sub_add_cancel a (e i) ▸ contract_mem (insert_idem i S ▸ wedge_mem (by rwa [sub_add_cancel])), _, contract_mem h,
    by rw [add_comm, diff_contract]; simp⟩, fun ⟨_, h, _, k, z⟩ => z ▸ add_mem (mem_chains.2 fun T => (mem_chains.1 h T).imp_right (by grind)) (wedge_mem k)⟩

theorem part_pair (n : i ∉ S) : part M x (insert i S) (u + wedge M i v) = part M x S u + wedge M i ((x i).1 • u - part M x S v) := by
  simp only [part_insert n, map_add, map_sub, diff_diff, diff_smul, smul_zero, add_zero]
  rw [diff_comm (Pi.single i 1)]; abel

theorem smul_mem_bounds (m : s ∈ 𝒜 g) : v ∈ bounds M x e S a → s • v ∈ bounds M x e S (a + g) := fun ⟨_, h, k⟩ => ⟨_, smul_mem_chains m h, by rw [diff_smul, k]⟩

theorem smul_mem_cycles (m : s ∈ 𝒜 g) : v ∈ cycles M x e S a → s • v ∈ cycles M x e S (a + g) := fun ⟨h, (k : _ = _)⟩ => ⟨smul_mem_chains m h, by simp_all⟩

theorem smul_bounds (m : i ∈ S) : v ∈ cycles M x e S a → (x i).1 • v ∈ bounds M x e S (a + e i) := fun ⟨h, (k : part M x S v = 0)⟩ =>
  ⟨_, contract_mem (by rwa [insert_eq_of_mem m]), by simpa [m, k] using diff_contract (x := fun i => if i ∈ S then x i else 0) (i := i) (v := v)⟩

theorem killed_mul {t} (m : s ∈ 𝒜 g) : killed ℓ M x e S a b (t * s) ≤ killed ℓ M x e S a (a + g) s + killed ℓ M x e S (a + g) b t :=
  (ℓ.triangle ..).trans <| (add_comm ..).trans_le <| add_le_add le_rfl <| gauge_le ℓ (DistribSMul.toLinearMap Λ _ s) fun v h =>
    ⟨⟨smul_mem_cycles m h.1, by simpa [mul_smul] using h.2⟩, (⟨h.1, ·⟩)⟩

variable (deg : ∀ i, (x i).1 ∈ 𝒜 (e i))
include deg

theorem part_mem (h : v ∈ chains M e S a) : part M x S v ∈ chains M e S a := by
  suffices ∀ T ⊆ S, part M x T v ∈ chains M e S a from this S le_rfl
  intro T l
  induction T using Finset.induction with
  | empty => exact Set.mem_of_eq_of_mem (funext fun _ => by simp [diff_apply]) (chains M e S a).zero_mem
  | insert i T n ih =>
    rw [part_insert n, ← diff_smul]; exact add_mem (ih (by grind)) (insert_eq_of_mem (l (mem_insert_self ..)) ▸ wedge_mem (smul_mem_chains (deg i) h))

theorem killed_le (n : i ∉ S) : killed ℓ M x e S a (a + e i) (x i) ≤ hom ℓ M x e (insert i S) a := by
  refine le_trans (ℓ.mono ?_ ?_) (ℓ.map_le (contract M i ∘ₗ wedge M i) ..)
  · rintro u ⟨⟨h, z : part M x S u = 0⟩, v, k, y⟩
    exact ⟨_, ⟨mem_insert_iff.2 ⟨u, h, v, k, rfl⟩, (part_pair n).trans (by simp [z, y])⟩, (contract_wedge n h k).2⟩
  rintro _ ⟨_, ⟨_, m, rfl⟩, rfl⟩
  obtain ⟨u, h, v, k, rfl⟩ := mem_insert_iff.1 m
  exact ⟨u, h, by rw [part_pair n]; exact (contract_wedge n (part_mem deg h) (sub_mem (smul_mem_chains (deg i) h) (part_mem deg k))).2.symm⟩

theorem hom_insert (n : i ∉ S) : hom ℓ M x e (insert i S) a ≤ hom ℓ M x e S a + hom ℓ M x e S (a + e i) := by
  refine (ℓ.triangle _ ((cycles M x e S (a + e i)).map (wedge M i) ⊔ bounds M x e (insert i S) a) _).trans (add_le_add (gauge_le ℓ (contract M i ∘ₗ wedge M i) ?_) ?_)
  · rintro _ ⟨m, z : part M x _ _ = 0⟩
    obtain ⟨u, h, v, k, rfl⟩ := mem_insert_iff.1 m
    have := contract_wedge n (part_mem deg h) (sub_mem (smul_mem_chains (deg i) h) (part_mem deg k))
    rw [← part_pair n, z, map_zero, map_zero, map_zero] at this
    rw [LinearMap.comp_apply, (contract_wedge n h k).2]
    refine ⟨⟨h, this.2.symm⟩, fun ⟨t, o, y⟩ => mem_sup.2 ⟨_, ⟨v - (x i).1 • t, ⟨sub_mem k (smul_mem_chains (deg i) o), ?_⟩, rfl⟩, _,
      ⟨_, mem_insert_iff.2 ⟨t, o, 0, zero_mem _, rfl⟩, rfl⟩, ?_⟩⟩
    · simp [y, sub_eq_zero.1 this.1.symm]
    · rw [part_pair n, y]; simp only [map_sub, map_zero]; abel
  rw [ℓ.sup_self]
  refine le_trans (ℓ.anti_right ?_) (ℓ.map_le (wedge M i) ..)
  rintro _ ⟨_, ⟨v, m, rfl⟩, rfl⟩
  exact ⟨_, mem_insert_iff.2 ⟨0, zero_mem _, -v, neg_mem m, rfl⟩, (part_pair n).trans (by simp)⟩

theorem hom_map [Fintype τ] (f : τ ↪o σ) : hom ℓ M x e (univ.map f.toEmbedding) a = hom ℓ M (x ∘ f) (e ∘ f) univ a := by
  refine (homology_map ℓ (LinearMap.funLeft Λ (Tot M) (Finset.map f.toEmbedding)) (fun _ => part_mem deg) (fun v m z => funext fun T => ?_) fun v => funext fun T => ?_).trans
    (congrArg _ (le_antisymm (map_le_iff_le_comap.2 fun v m => mem_chains.2 fun T => by
      have := (mem_chains.1 m (T.map f.toEmbedding)).1
      rw [sum_map] at this; exact ⟨this, by simp⟩) fun v m => ?_))
  · by_cases h : T ⊆ univ.map f.toEmbedding
    exacts [let ⟨T, _, e⟩ := subset_map_iff.1 h; e ▸ congrFun z T, (mem_chains.1 m T).2 h]
  · simp [diff_apply, Koszul.sign, map_erase]
  have i := (Finset.map_injective f.toEmbedding).extend_apply v 0
  refine ⟨Function.extend (Finset.map f.toEmbedding) v 0, mem_chains.2 fun T => ?_, funext i⟩
  obtain ⟨T, rfl⟩ | n := em (∃ U : Finset τ, U.map f.toEmbedding = T)
  · rw [sum_map, i]; exact ⟨(mem_chains.1 m T).1, by simp⟩
  · simp [Function.extend_apply' _ _ _ n]

end

end FormsAsCovers.Summit.Robustness.Link
