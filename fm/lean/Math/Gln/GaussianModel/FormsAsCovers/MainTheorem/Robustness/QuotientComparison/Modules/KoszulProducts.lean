import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Modules.KoszulHomology
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Algebra

set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Link

open QuaternionForms RamanujanBound RamanujanBound.Pairing Finset Submodule
open Summit.Model (block block_apply)
open scoped ENNReal

noncomputable section

variable {Λ G B 𝓢 σ : Type} [Ring Λ] (ℓ : Gauge Λ) [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike 𝓢 B] [AddSubgroupClass 𝓢 B] {𝒜 : G → 𝓢} [GradedRing 𝒜]
  (M : GrMod 𝒜 (ModuleCat.{0} Λ)) [LinearOrder σ] [Fintype σ] {k l r m n : ℕ} {a b c g g' p : G} {η : ℝ≥0∞}

abbrev differential (y : Fin k → Subring.center B) (g a : G) :=
  block M (fun T : Finset (Fin k) => a + #T • g) (fun T : Finset (Fin k) => a + #T • g) fun U T => (Koszul.coef y U T).1

def kos (y : Fin k → Subring.center B) (g a : G) : ℝ≥0∞ := ℓ (differential M y g a).ker (differential M y g a).range

variable {M}

theorem kos_eq {y : Fin k → Subring.center B} (deg : ∀ i, (y i).1 ∈ 𝒜 g) : kos ℓ M y g a = hom ℓ M y (fun _ => g) univ a := by
  refine .trans (by simp [kos, homology]) ((homology_map ℓ (D := differential M y g a) (U := ⊤) (LinearMap.piMap fun _ => Tot.of M _) (fun _ => id)
    (fun v _ z => funext fun T => by simpa using congrFun z T) fun v => funext fun U => ?_).trans (congrArg _ (Submodule.ext fun v => ?_)))
  · simp only [part, mem_univ, ite_true]
    change Tot.of M _ (differential M y g a v U) = Koszul.d y (fun T => Tot.of M _ (v T)) U
    rw [block_apply, map_sum, Koszul.d_eq_sum]
    refine sum_congr rfl fun T _ => ?_
    by_cases h : #U = #T + 1; swap; simp [Koszul.coef_eq_zero y h]
    refine (Tot.smul_of M (g := g) ?_ (by rw [h]; module) _).symm
    rw [Koszul.coef, AddSubmonoidClass.coe_finsetSum]
    exact sum_mem fun i _ => by split; exacts [zsmul_mem (deg i) _, zero_mem _]
  rw [mem_chains]; simp only [subset_univ, not_true, IsEmpty.forall_iff, and_true]
  rw [forall_congr' fun T : Finset (Fin k) => show v T ∈ (Tot.of M (a + ∑ _ ∈ T, g)).range ↔ v T ∈ (Tot.of M (a + #T • g)).range by rw [sum_const]]
  exact ⟨fun ⟨w, _, e⟩ T => ⟨w T, congrFun e T⟩, fun h => ⟨(h · |>.choose), trivial, funext (h · |>.choose_spec)⟩⟩

def AreNested (Ω : ℕ → Set G) (E : Set G) : Prop := Antitone Ω ∧ ∀ g ∈ E, ∀ n, ∀ a ∈ Ω (n + 1), a + g ∈ Ω n

section

variable {x : σ → Subring.center B} {e : σ → G} {Ω : ℕ → Set G} (deg : ∀ i, (x i).1 ∈ 𝒜 (e i)) (nest : AreNested Ω (.range e)) {S T : Finset σ}
include deg nest

theorem hom_union (h : ∀ a ∈ Ω 0, hom ℓ M x e S a ≤ η) : ∀ a ∈ Ω #T, hom ℓ M x e (T ∪ S) a ≤ 2 ^ #T * η := by
  induction T using Finset.induction with
  | empty => simpa
  | insert i T n ih =>
    rw [card_insert_of_notMem n, insert_union, pow_succ', mul_assoc, two_mul]
    intro a m
    have := ih a (nest.1 (by omega) m)
    by_cases k : i ∈ T ∪ S
    · rw [insert_eq_of_mem k]; exact le_add_right this
    · exact (hom_insert ℓ deg k).trans (add_le_add this (ih _ (nest.2 _ ⟨i, rfl⟩ _ a m)))

theorem killed_prod (L : List σ) (h : ∀ i ∈ L, i ∉ S ∧ ∀ a ∈ Ω n, hom ℓ M x e (insert i S) a ≤ η) :
    ∀ a ∈ Ω (n + L.length), killed ℓ M x e S a (a + (L.map e).sum) (L.map x).prod.1 ≤ L.length * η := by
  induction L with
  | nil => exact fun a _ => (ℓ.eq_zero fun v m => by simpa using m.2).trans_le bot_le
  | cons i L ih =>
    intro a m
    obtain ⟨⟨o, k⟩, h⟩ := List.forall_mem_cons.1 h
    grw [List.map_cons, List.map_cons, List.prod_cons, List.sum_cons, mul_comm (x i), Subring.coe_mul, ← add_assoc, killed_mul ℓ (deg i), killed_le ℓ deg o, k a (nest.1 (by omega) m),
      ih h _ (nest.2 _ ⟨i, rfl⟩ _ a m)]
    simp [add_mul, add_comm]

omit nest in
theorem hom_le_killed {s : B} (m : s ∈ 𝒜 g) (h : s ∈ Ideal.span ((x · |>.1) '' S)) : hom ℓ M x e S a ≤ killed ℓ M x e S a (a + g) s := ℓ.mono_left fun v z => ⟨z, by
  obtain ⟨c, k⟩ := (Fintype.mem_span_image_iff_exists_fun B).1 h
  change s • v ∈ bounds M x e S _
  rw [← DirectSum.decompose_of_mem_same 𝒜 m, ← k, ← GradedRing.proj_apply, map_sum, Finset.sum_smul]
  refine sum_mem fun i _ => ?_
  rw [GradedRing.proj_apply, ← sub_add_cancel g (e i), smul_eq_mul, DirectSum.coe_decompose_mul_add_of_right_mem 𝒜 (deg i), mul_smul, add_comm _ (e i), ← add_assoc]
  exact smul_mem_bounds (SetLike.coe_mem _) (smul_bounds i.2 z)⟩

theorem hom_le (h : ∀ T, S ⊆ T → (∃ U ⊆ T, ∀ a ∈ Ω 0, hom ℓ M x e U a ≤ η) ∨ ∃ L : List σ, L.length = m ∧ (∀ i ∈ L, i ∉ T) ∧ (L.map x).prod.1 ∈ Ideal.span ((x · |>.1) '' S)) :
    ∀ a ∈ Ω ((m + 1) * (Fintype.card σ + 1)), hom ℓ M x e S a ≤ 2 ^ ((m + 1) * (Fintype.card σ + 1)) * η := by
  suffices ∀ n T, S ⊆ T → #Tᶜ < n → ∀ a ∈ Ω (m * n + (Fintype.card σ + 1)), hom ℓ M x e T a ≤ 2 ^ (m * n + (Fintype.card σ + 1)) * η from
    add_one_mul m _ ▸ this _ S le_rfl (Nat.lt_succ_of_le (card_le_univ _))
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro T sub lt a mem
    obtain ⟨U, l, h⟩ | ⟨L, rfl, out, span⟩ := h T sub
    · have := card_le_univ T
      grw [← union_eq_left.2 l, hom_union ℓ deg nest h a (nest.1 (by omega) mem)]; gcongr; exacts [one_le_two, by omega]
    grw [hom_le_killed ℓ deg (g := (L.map e).sum) (by simpa [Function.comp_def] using SetLike.list_prod_map_mem_graded L e (x · |>.1) fun i _ => deg i) (Ideal.span_mono (Set.image_mono sub) span),
      killed_prod ℓ deg nest L (fun i k => ⟨out i k, ih _ (sub.trans (subset_insert ..)) (by
        have := card_erase_add_one (mem_compl.2 (out i k)); rw [compl_insert]; omega)⟩) a (nest.1 (by grind) mem), ← mul_assoc, mul_add_one, add_right_comm, pow_add _ _ L.length, mul_comm _ (2 ^ L.length)]
    gcongr; exact_mod_cast Nat.lt_two_pow_self.le

end

theorem kos_product {y : Fin k → Subring.center B} {w : Fin l → Subring.center B} {z : Fin r → Subring.center B} {Ω : ℕ → Set G} (dy : ∀ i, (y i).1 ∈ 𝒜 g) (dw : ∀ i, (w i).1 ∈ 𝒜 g')
    (dz : ∀ i, (z i).1 ∈ 𝒜 p) (span : ∀ i j, (y i * w j).1 ^ m ∈ Ideal.span (.range (z · |>.1))) (nest : AreNested Ω {g, g', p})
    (h : ∀ a ∈ Ω 0, kos ℓ M y g a ≤ η ∧ kos ℓ M w g' a ≤ η) (e : (m + m + 1) * (k + l + r + 1) = n) : ∀ a ∈ Ω n, kos ℓ M z p a ≤ 2 ^ n * η := by
  let x := Fin.append (Fin.append y w) z
  let E := Fin.append (Fin.append (fun _ : Fin k => g) fun _ : Fin l => g') fun _ : Fin r => p
  have deg : ∀ i, (x i).1 ∈ 𝒜 (E i) := by simp only [Fin.forall_fin_add, x, E, Fin.append_left, Fin.append_right]; exact ⟨⟨dy, dw⟩, dz⟩
  have key {k y g} (f : Fin k ↪o _) (h : ∀ i, x (f i) = y i ∧ E (f i) = g) (a) : kos ℓ M y g a = hom ℓ M x E (univ.map f.toEmbedding) a := by
    rw [hom_map ℓ deg, kos_eq ℓ fun i => (h i).1 ▸ (h i).2 ▸ deg _]; simp only [Function.comp_def, h]
  simp only [key (y := z) (g := p) (Fin.natAddOrderEmb _) fun _ => ⟨Fin.append_right .., Fin.append_right ..⟩]
  obtain rfl : (m + m + 1) * (Fintype.card (Fin (k + l + r)) + 1) = n := by rwa [Fintype.card_fin]
  refine hom_le ℓ deg ⟨nest.1, Set.forall_mem_range.2 fun i => nest.2 _ (by revert i; simp [Fin.forall_fin_add, E])⟩ fun T _ => ?_
  let f := (Fin.castAddOrderEmb (n := k) l).trans (Fin.castAddOrderEmb r)
  let f' := (Fin.natAddOrderEmb (m := l) k).trans (Fin.castAddOrderEmb r)
  have u i : x (f i) = y i ∧ E (f i) = g := ⟨(Fin.append_left ..).trans (Fin.append_left ..), (Fin.append_left ..).trans (Fin.append_left ..)⟩
  have v i : x (f' i) = w i ∧ E (f' i) = g' := ⟨(Fin.append_left ..).trans (Fin.append_right ..), (Fin.append_left ..).trans (Fin.append_right ..)⟩
  by_cases! a : ∀ i, f i ∈ T
  · exact .inl ⟨_, forall_mem_map.2 fun i _ => a i, fun b m => key f u b ▸ (h b m).1⟩
  by_cases! b : ∀ i, f' i ∈ T
  · exact .inl ⟨_, forall_mem_map.2 fun i _ => b i, fun b m => key f' v b ▸ (h b m).2⟩
  obtain ⟨⟨i, a⟩, j, b⟩ := a, b
  refine .inr ⟨.replicate m (f i) ++ .replicate m (f' j), by simp, by grind, Ideal.span_mono ?_ (Set.mem_of_eq_of_mem
    (congrArg Subtype.val (show _ = (y i * w j) ^ m by simp [u, v, mul_pow])) (span i j))⟩
  exact Set.range_subset_iff.2 fun i => ⟨_, mem_map_of_mem _ (mem_univ i), congrArg Subtype.val (Fin.append_right ..)⟩

theorem mem_rows {v : Finset σ → Tot M} : v ∈ chains M (fun _ => g) univ a ↔ ∀ T, v T ∈ (Tot.of M (a + #T • g)).range :=
  mem_chains.trans (forall_congr' fun T => by rw [sum_const]; simp)

theorem kos_single {y : Subring.center B} (deg : y.1 ∈ 𝒜 g) : kos ℓ M ![y] g a ≤ ℓ (M.act a (a + g) y).hom.ker ⊥ + ℓ ⊤ (M.act a (a + g) y).hom.range := by
  have all {p : Finset (Fin 1) → Prop} : (∀ T, p T) ↔ p ∅ ∧ p {0} := ⟨fun h => ⟨h _, h _⟩, fun h T => by obtain rfl | rfl := (by decide +revert : T = ∅ ∨ T = {0}) <;> tauto⟩
  have mem {v} : v ∈ chains M (fun _ : Fin 1 => g) univ a ↔ v ∅ ∈ (Tot.of M a).range ∧ v {0} ∈ (Tot.of M (a + g)).range := by
    rw [mem_rows, all, card_empty, card_singleton, zero_smul, one_smul, add_zero]
  have d {v w} : part M ![y] univ v = w ↔ 0 = w ∅ ∧ y.1 • v ∅ = w {0} := by rw [funext_iff, all]; simp [diff_apply, Koszul.sign]; exact fun _ => .rfl
  have act := Tot.smul_of M deg (add_comm g a)
  rw [kos_eq ℓ (by simpa), ← ℓ.map_eq (Tot.of_injective M a), ← ℓ.map_eq (Tot.of_injective M (a + g)) ⊤]
  refine (ℓ.triangle _ (chains M (fun _ => g) univ a ⊓ (LinearMap.proj ∅).ker) _).trans (add_le_add (gauge_le ℓ (.proj ∅) fun v ⟨m, z⟩ => ?_) (gauge_le ℓ (.proj {0}) fun v ⟨m, z⟩ => ?_))
  · obtain ⟨u, e⟩ := (mem.1 m).1
    exact ⟨⟨u, by simpa [← e, act] using (d.1 z).2, e⟩, fun h => ⟨m, by simpa using h⟩⟩
  refine ⟨by simpa using (mem.1 m).2, ?_⟩
  rintro ⟨_, ⟨u, rfl⟩, e⟩
  exact ⟨Pi.single ∅ (Tot.of M a u), mem.2 (by simp), d.2 ⟨z.symm, by simpa [act] using e⟩⟩

theorem kos_pair {y z : Subring.center B} (dy : y.1 ∈ 𝒜 g) (dz : z.1 ∈ 𝒜 g) (ab : a + g = b) (bc : b + g = c) (low : ∀ v, M.act a b y v = 0 → v = 0)
    (mid : ∀ s t, M.act b c y t = M.act b c z s → ∃ v, M.act a b y v = s ∧ M.act a b z v = t) (top : ∀ v, ∃ s t, M.act b c y t + M.act b c z s = v) : kos ℓ M ![y, z] g a = 0 := by
  have all {p : Finset (Fin 2) → Prop} : (∀ T, p T) ↔ p ∅ ∧ p {0} ∧ p {1} ∧ p {0, 1} :=
    ⟨fun h => by simp only [h, and_self], fun h T => by obtain rfl | rfl | rfl | rfl := (by decide +revert : T = ∅ ∨ T = {0} ∨ T = {1} ∨ T = {0, 1}) <;> tauto⟩
  have mem {v} : v ∈ chains M (fun _ : Fin 2 => g) univ a ↔ v ∅ ∈ (Tot.of M a).range ∧ v {0} ∈ (Tot.of M b).range ∧ v {1} ∈ (Tot.of M b).range ∧ v {0, 1} ∈ (Tot.of M c).range := by
    rw [mem_rows, all, card_empty, card_singleton, card_singleton, card_pair (by decide), zero_smul, one_smul, add_zero, two_smul, ← add_assoc, ab, bc]
  have d {v w} : part M ![y, z] univ v = w ↔ 0 = w ∅ ∧ y.1 • v ∅ = w {0} ∧ z.1 • v ∅ = w {1} ∧ y.1 • v {1} + -(z.1 • v {0}) = w {0, 1} := by
    rw [funext_iff, all]; simp [diff_apply, Koszul.sign, show ({0, 1} : Finset (Fin 2)).erase 1 = {0} by decide, Subring.smul_def]
  have act {s} (m : s ∈ 𝒜 g) := And.intro (Tot.smul_of M m ((add_comm ..).trans ab)) (Tot.smul_of M m ((add_comm ..).trans bc))
  refine (kos_eq ℓ (by simp [dy, dz])).trans (ℓ.eq_zero fun v ⟨m, k⟩ => ?_)
  obtain ⟨⟨o, e₀⟩, ⟨s, e₁⟩, ⟨t, e₂⟩, u, e₃⟩ := mem.1 m
  obtain ⟨-, i, -, j⟩ := d.1 k
  obtain rfl := low o (by simpa [← e₀, act dy] using i)
  obtain ⟨r, rfl, rfl⟩ := mid s t (Tot.of_injective M c (by simpa [← e₁, ← e₂, act dy, act dz, add_neg_eq_zero] using j))
  obtain ⟨s, t, rfl⟩ := top u
  exact ⟨Pi.single ∅ (Tot.of M a r) + Pi.single {0} (Tot.of M b (-s)) + Pi.single {1} (Tot.of M b t), mem.2 (by simp +decide),
    d.2 (by simp [← e₀, ← e₁, ← e₂, ← e₃, act dy, act dz])⟩

end

end FormsAsCovers.Summit.Robustness.Link
