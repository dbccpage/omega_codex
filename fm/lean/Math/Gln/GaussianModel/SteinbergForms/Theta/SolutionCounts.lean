import Gln.GaussianModel.SteinbergForms.Theta.Defs
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
import Gln.GaussianModel.MaassForms.RichFields.ExactIsomorphism
import Gln.GaussianModel.MaassForms.RichFields.Point

noncomputable section
namespace SteinbergForms.Theta.Config
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub

variable {K K' K'' : Lin} [Tensor K] [Tensor K'] [Tensor K''] {J α β : Type} {S : Set Site} {g h : Equiv.Perm Site}

section
variable (c : Config K J)

@[simp] theorem comap_comap (p : α → J) (q : β → α) : (c.comap p).comap q = c.comap fun b => p (q b) := rfl
@[simp] theorem comap_id : c.comap (fun a => a) = c := rfl
theorem move_comap (p : α → J) (g) : (c.comap p).move g = (c.move g).comap p := rfl
theorem map_comap (p : α → J) (j : SitedFieldEmbedding K K') : (c.comap p).map j = (c.map j).comap p := rfl
@[simp] theorem move_one : c.move 1 = c := by simp [move, perm_one]
theorem move_move (g h) : (c.move h).move g = c.move (g * h) := by simp [move, perm_mul, Set.image_image]
theorem map_move (g) (j : SitedFieldEmbedding K K') : (c.move g).map j = (c.map j).move g := by ext : 1; exacts [rfl, funext fun _ => j.map_perm ..]
@[simp] theorem map_map (j : SitedFieldEmbedding K K') (j' : SitedFieldEmbedding K' K'') : (c.map j).map j' = c.map (j'.comp j) := rfl
@[simp] theorem map_id : c.map (.id K) = c := rfl

@[simps] def point (ξ : Galois.Point K K') : Config K' J := ⟨c.sites, c.countable, fun a => ξ (c.ker a), fun a => ξ.on (c.on a)⟩

theorem point_move (g) (ξ : Galois.Point K K') : (c.move g).point ξ = (c.point ξ).move g := by ext : 1; exacts [rfl, funext fun _ => ξ.map_perm ..]

theorem exists_disjoint (s : S.Countable) : ∃ g, Disjoint (c.move g).sites S := (Site.exists_disjoint c.countable s).imp fun _ h => h.symm

theorem off_of_disjoint {c : Config K J} {Y : α → K.Sub Unit} (d : Disjoint c.sites S) (o : ∀ a, On S (Y a)) : c.Off Y := fun a => On.compl (o a) d

theorem exists_off [Countable α] (Y : α → K.Sub Unit) : ∃ g, (c.move g).Off Y :=
  let ⟨_, s, o⟩ := exists_on_family Y
  (c.exists_disjoint s).imp fun _ d => off_of_disjoint d o

theorem Off.indep {c : Config K J} {Y : α → K.Sub Unit} (o : c.Off Y) (j a) : Indep (c.ker j) (Y a) := On.indep_compl (c.on j) (o a)
end

variable [Finite α] [Finite β] (c : Config K α) {Y Y' : α → K.Sub Unit} {X Z : K.Sub Unit} {ε δ : ℝ}

@[simp] theorem mem_sol {x} : x ∈ c.sol Y ↔ ∀ a, x ∈ c.ker a ⊔ Y a := mem_inter

theorem le_sol : X ≤ c.sol Y ↔ ∀ a, X ≤ c.ker a ⊔ Y a := ⟨fun h a _ m => c.mem_sol.1 (h m) a, fun h _ m => c.mem_sol.2 fun a => h a m⟩

theorem sol_le (Y) (a) : c.sol Y ≤ c.ker a ⊔ Y a := c.le_sol.1 le_rfl a

@[gcongr] theorem sol_mono (l : Y ≤ Y') : c.sol Y ≤ c.sol Y' := c.le_sol.2 fun a => (c.sol_le Y a).trans (sup_le_sup_left (l a) _)

theorem sol_mem {P : Class K} (k : ∀ a, P (c.ker a)) (y : ∀ a, P (Y a)) : P (c.sol Y) := P.inter fun a => P.sup (k a) (y a)

theorem on_sol (y : ∀ a, On S (Y a)) : On (c.sites ∪ S) (c.sol Y) := c.sol_mem (fun a => On.inl (c.on a)) fun a => On.inr (y a)

theorem perm_sol (g) (Y) : perm g (c.sol Y) = (c.move g).sol fun a => perm g (Y a) := by simp [sol]

theorem map_sol (j : SitedFieldEmbedding K K') (Y) : j (c.sol Y) = (c.map j).sol fun a => j (Y a) := by simp [sol]

theorem excess_solutions_le_sum [Fintype α] (c' : Config K α) (Y Y') : exc (c.sol Y) (c'.sol Y') ≤ ∑ a, exc (c.ker a ⊔ Y a) (c'.ker a ⊔ Y' a) := by
  classical
  have e (X : α → K.Sub Unit) : inter X = Finset.univ.inf X := by ext; simp
  rw [sol, sol, e, e]
  induction (Finset.univ : Finset α) using Finset.induction with
  | empty => simp
  | insert a s n h => grw [Finset.inf_insert, Finset.inf_insert, excess_inf_inf, h, Finset.sum_insert n]

variable {c} in
theorem exists_conj {c : Config K J} (o : c.Off Y) (o' : (c.move g).Off Y) : ∃ h, c.move h = c.move g ∧ ∀ a, perm h (Y a) = Y a := by
  obtain ⟨T, s, t, y⟩ := On.exists_countable_family fun a => On.inter (o a) (o' a)
  obtain ⟨h, a, b⟩ := Site.exists_glue₂ c.countable t g 1 (Set.disjoint_right.2 fun _ m => (s m).1)
    (by rw [Equiv.Perm.coe_one, Set.image_id]; exact Set.disjoint_right.2 fun _ m => (s m).2)
  exact ⟨h, Config.ext (Set.image_congr a) (funext fun j => On.congr (c.on j) a), fun j => On.fixed (y j) b⟩

variable {c} in
theorem count_eq_move (o : (c.move g).Off Y) : c.count Y = rk ((c.move g).sol Y) := by
  rw [count]
  refine IsGreatest.csSup_eq ⟨⟨g, o, rfl⟩, ?_⟩
  rintro _ ⟨h, o', rfl⟩
  have e : (c.move g).move (h * g⁻¹) = c.move h := by simp [move_move]
  obtain ⟨k, a, b⟩ := exists_conj o (e ▸ o')
  rw [← (perm k).rk_eq ((c.move g).sol Y), perm_sol, a, e, funext b]

variable {c} in
theorem count_eq (o : c.Off Y) : c.count Y = rk (c.sol Y) := by rw [count_eq_move (g := 1)] <;> simp [o]

@[simp] theorem count_move (g) (Y) : (c.move g).count Y = c.count Y := by
  obtain ⟨h, o⟩ := (c.move g).exists_off Y
  rw [count_eq_move o]; rw [move_move] at o ⊢; rw [count_eq_move o]

@[elab_as_elim] theorem induction_of_disjoint_sites {P : Config K J → Prop} (c : Config K J) (s : S.Countable) (move : ∀ c g, P (Config.move c g) → P c)
    (h : ∀ c, Disjoint c.sites S → P c) : P c := let ⟨g, d⟩ := c.exists_disjoint s; move c g (h _ d)

@[simp] theorem count_nonneg (Y) : 0 ≤ c.count Y := by obtain ⟨g, o⟩ := c.exists_off Y; simp [count_eq_move o]

theorem count_le_one (Y) : c.count Y ≤ 1 := by obtain ⟨g, o⟩ := c.exists_off Y; simp [count_eq_move o, rk_le_one]

@[simp] theorem count_map (j : SitedFieldEmbedding K K') (Y : α → K.Sub Unit) : (c.map j).count (fun a => j (Y a)) = c.count Y := by
  obtain ⟨g, o⟩ := c.exists_off Y
  rw [count_eq_move o, count_eq_move (g := g) fun a => j.on (o a), ← map_move, ← map_sol, j.rk_eq]

@[simp] theorem count_perm (g) (Y : α → K.Sub Unit) : c.count (fun a => perm g (Y a)) = c.count Y := by
  obtain ⟨h, o⟩ := c.exists_off Y
  have o' : ((c.move h).move g).Off fun a => perm g (Y a) := fun a => by rw [move_sites, ← g.image_compl]; exact On.image (o a) g
  rw [count_eq_move o, ← c.count_move h, count_eq_move o', ← perm_sol, Emb.rk_eq]

theorem count_le_point (ξ : Galois.Point K K') (Y : α → K.Sub Unit) : c.count Y ≤ (c.point ξ).count fun a => ξ (Y a) := by
  obtain ⟨g, o⟩ := c.exists_off Y
  rw [count_eq_move o, count_eq_move (g := g) fun a => ξ.on (o a), ← point_move, ← ξ.rk_eq]
  exact rk_mono ((le_sol _).2 fun a => (ξ.mono (sol_le _ Y a)).trans (ξ.map_sup_of_indep (o.indep a a)).le)

theorem count_comap_le (c : Config K J) {p : α → J} {q : β → J} {Y' : β → K.Sub Unit}
    (h : ∀ b, c.ker (q b) = ⊤ ∨ Y' b = ⊤ ∨ ∃ a, c.ker (p a) ≤ c.ker (q b) ∧ Y a ≤ Y' b) : (c.comap p).count Y ≤ (c.comap q).count Y' := by
  obtain ⟨g, o⟩ := c.exists_off (Sum.elim Y Y')
  rw [count_eq_move (g := g) (Y := Y) fun a => o (.inl a), count_eq_move (g := g) (Y := Y') fun a => o (.inr a)]
  refine rk_mono ((le_sol _).2 fun b => ?_)
  obtain e | e | ⟨a, k, y⟩ := h b
  · simp [e]
  · simp [e]
  exact (sol_le _ Y a).trans (sup_le_sup ((perm g).mono k) y)

@[gcongr] theorem count_mono (l : Y ≤ Y') : c.count Y ≤ c.count Y' := c.count_comap_le (p := id) (q := id) fun a => .inr (.inr ⟨a, le_rfl, l a⟩)

theorem count_le_comap (p : β → α) (Y) : c.count Y ≤ (c.comap p).count fun b => Y (p b) :=
  c.count_comap_le (p := id) fun b => .inr (.inr ⟨p b, le_rfl, le_rfl⟩)

theorem count_comap (p : β → α) (h : ∀ a, Y a = ⊤ ∨ ∃ b, p b = a) : ((c.comap p).count fun b => Y (p b)) = c.count Y :=
  (c.count_le_comap p Y).antisymm' (c.count_comap_le (q := id) fun a => .inr ((h a).imp_right (.imp fun b e => by simp [e])))

@[simp] theorem count_top : c.count (fun _ => ⊤) = 1 := by
  rw [count_eq fun _ => (On _).top, top_unique (c.le_sol.2 (by simp))]; simp

theorem count_comap_le_add [Fintype α] (c : Config K J) (p q : α → J) (Y Y' : α → K.Sub Unit) :
    (c.comap p).count Y ≤ (c.comap q).count Y' + ∑ a, (exc (c.ker (p a)) (c.ker (q a)) + (1 - rk (c.ker (q a))) * exc (Y a) (Y' a)) := by
  obtain ⟨g, o⟩ := c.exists_off (Sum.elim Y Y')
  rw [count_eq_move (g := g) (Y := Y) fun a => o (.inl a), count_eq_move (g := g) (Y := Y') fun a => o (.inr a)]
  grw [rk_le_rk_add_excess _ (((c.comap q).move g).sol Y'), excess_solutions_le_sum]
  gcongr with a
  have e := excess_sup_pow₂ (o.indep (q a) (.inl a)).symm (o.indep (q a) (.inr a)).symm
  simp only [pow_unit, Sum.elim_inl, Sum.elim_inr, move_ker, Emb.rk_eq, sup_comm _ (perm g _), comap_ker] at e ⊢
  grw [excess_triangle₄ _ (perm g (c.ker (q a)) ⊔ Y a), excess_sup_right_le, e, Emb.excess_hom_eq, mul_comm]

theorem count_le_add [Fintype α] (Y Y' : α → K.Sub Unit) : c.count Y ≤ c.count Y' + ∑ a, exc (Y a) (Y' a) := by
  refine (c.count_comap_le_add id id Y Y').trans (add_le_add le_rfl (Finset.sum_le_sum fun a _ => ?_))
  rw [excess_self₃, zero_add]; exact mul_le_of_le_one_left (exc_nonneg ..) (by simp)

theorem dist_count_le [Fintype α] (Y Y' : α → K.Sub Unit) : dist (c.count Y) (c.count Y') ≤ ∑ a, dist (Y a) (Y' a) := by
  rw [Real.dist_eq, abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  constructor
  · grw [c.count_le_add Y Y']; gcongr; exact excess_le_dist₂ ..
  · grw [c.count_le_add Y' Y]; gcongr; rw [dist_comm]; exact excess_le_dist₂ ..

@[fun_prop] theorem continuous_count : Continuous c.count := by
  have := Fintype.ofFinite α
  refine (LipschitzWith.of_dist_le_mul (K := Fintype.card α) fun Y Y' => (c.dist_count_le Y Y').trans ?_).continuous
  simpa using Finset.sum_le_sum (s := .univ) fun a _ => dist_le_pi_dist Y Y' a

theorem count_unique [Unique α] (Y : α → K.Sub Unit) : c.count Y = 1 - (1 - rk (c.ker default)) * (1 - rk (Y default)) := by
  obtain ⟨g, o⟩ := c.exists_off Y
  rw [count_eq_move o, show (c.move g).sol Y = (c.move g).ker default ⊔ Y default by ext; simp [Unique.forall_iff], (o.indep _ _).rk_sup]; simp

theorem rk_ker (c : Config K J) (j : J) : rk (c.ker j) = (c.comap fun _ : Unit => j).count fun _ => ⊥ := by simp [count_unique, rk_bot]

variable {c} {c' c'' : Config K α}

theorem Below.refl (c : Config K α) : c.Below c 0 := by simp [Below]

theorem Below.trans (h : c.Below c' ε) (k : c'.Below c'' δ) : c.Below c'' (ε + δ) := fun Y => by linarith [h Y, k Y]

theorem Below.mono (h : c.Below c' ε) (l : ε ≤ δ) : c.Below c' δ := fun Y => by linarith [h Y]

theorem Below.nonneg (h : c.Below c' ε) : 0 ≤ ε := by simpa using h fun _ => ⊤

@[simp] theorem below_move : (c.move g).Below (c'.move h) ε ↔ c.Below c' ε := by simp [Below]

theorem exists_merge (p : β → α) (Y : β → K.Sub Unit) : ∃ Y' : α → K.Sub Unit, ∀ c : Config K α, (c.comap p).count Y = c.count Y' := by
  classical
  have := Fintype.ofFinite β
  refine ⟨fun a => Finset.inf {b | p b = a} Y, fun c => ?_⟩
  obtain ⟨g, o⟩ := c.exists_off Y
  have on (s : Finset β) : On (c.move g).sitesᶜ (s.inf Y) := (On _).finsetInf fun b _ => o b
  have e (a) (s : Finset β) : (c.move g).ker a ⊔ s.inf Y = s.inf fun b => (c.move g).ker a ⊔ Y b := by
    induction s using Finset.induction with
    | empty => simp
    | insert b s _ h =>
      rw [Finset.inf_insert, Finset.inf_insert, ← h]
      simpa only [pow_unit, sup_comm] using inf_sup_pow (o.indep a b).symm (On.indep_compl ((c.move g).on a) (on s)).symm
  rw [count_eq_move (g := g) o, count_eq_move (g := g) fun _ => on _]
  congr 1; ext x; simp only [mem_sol, e, mem_finsetInf, Finset.mem_filter_univ]
  exact ⟨fun h a b e => e ▸ h b, fun h b => h _ b rfl⟩

theorem Below.comap (h : c.Below c' ε) (p : β → α) : (c.comap p).Below (c'.comap p) ε := fun Y => by
  obtain ⟨Y', e⟩ := exists_merge p Y
  rw [e, e]; exact h Y'

theorem below_of_le (c : Config K J) {p q : α → J} (h : ∀ a, c.ker (p a) ≤ c.ker (q a)) : (c.comap p).Below (c.comap q) 0 := fun Y => by
  rw [add_zero]; exact c.count_comap_le fun a => .inr (.inr ⟨a, h a, le_rfl⟩)

theorem below_sum [Fintype α] (c : Config K J) (p q : α → J) : (c.comap p).Below (c.comap q) (∑ a, exc (c.ker (p a)) (c.ker (q a))) := fun Y => by
  simpa using c.count_comap_le_add p q Y Y

namespace Equiv
variable {c c' c'' : Config K J}

@[refl] protected theorem refl (c : Config K J) : c.Equiv c := fun _ _ _ _ => rfl
@[symm] protected theorem symm (h : c.Equiv c') : c'.Equiv c := fun _ _ p Y => (h p Y).symm
@[trans] protected theorem trans (h : c.Equiv c') (k : c'.Equiv c'') : c.Equiv c'' := fun _ _ p Y => (h p Y).trans (k p Y)
theorem comap {I : Type} (h : c.Equiv c') (q : I → J) : (c.comap q).Equiv (c'.comap q) := fun _ _ p Y => h (fun a => q (p a)) Y
theorem below (h : c.Equiv c') (p : α → J) : (c.comap p).Below (c'.comap p) 0 := fun Y => by simp [h p Y]
theorem rk_ker (h : c.Equiv c') (j) : rk (c.ker j) = rk (c'.ker j) := by rw [Config.rk_ker, Config.rk_ker, h]
end Equiv

theorem equiv_move (c : Config K J) (g) : (c.move g).Equiv c := fun _ _ p Y => (c.comap p).count_move g Y

end SteinbergForms.Theta.Config
