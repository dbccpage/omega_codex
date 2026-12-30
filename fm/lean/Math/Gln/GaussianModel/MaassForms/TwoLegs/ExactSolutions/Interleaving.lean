import Gln.GaussianModel.MaassForms.TwoLegs.ExactSolutions.BlockFrames

namespace Maass.Legs.Exact
open GaussianFoundations Finset
open Blocks.Jet hiding step_mono
variable {τ : Scale} {F : Type} [Field F] [NumberField F] {L : Lin} [World L] {β : ℝ} {k : τ → ℕ} (len : IsLen (fun i => Blocks.size (k i)) β)
  (𝓦 : Wide τ F L) (pos : 0 < β) (B : Chart fun i => Fin (Blocks.size (k i))) (one : op 𝓦.toMatrices B (fun _ => 1) = 1)

theorem compare {X : Marked F L} {Y : (blocks len 𝓦 pos B one).Line} {m : ℕ} (D : ℕ) (e : Y.mark = X) (p : 0 < m) :
    β * rk (Y.sections m (D + 1)) = count 𝓦.toMatrices X (m * β) ((D + 1 : ℕ) * β) ∧ ∀ {a}, X a = ⊤ → ∀ t,
      ((D + 1 + #X.support) * β < t → Y.step m a D ≤ step 𝓦.toMatrices X (m * β) a t) ∧
        (t < (D - #X.support) * β → step 𝓦.toMatrices X (m * β) a t ≤ Y.step m a D) := by
  obtain ⟨R, sub, c, r⟩ := X.exists_on (e ▸ Y.off)
  obtain ⟨T, u, V, w, whole, d, v, inj, range, cut⟩ := exists_unpack len 𝓦 pos B one D c (Set.subset_compl_iff_disjoint_right.1 sub)
  change On (R ∪ (blocks len 𝓦 pos B one).sites)ᶜ V at v
  generalize blocks len 𝓦 pos B one = 𝓑 at *
  have o b := On.compl (r b) d
  have graph a : On (R ∪ 𝓑.sites) (𝓑.graph a) := On.inr (𝓑.on_graph a)
  have mark b : On (R ∪ 𝓑.sites) (Y.mark b) := e ▸ On.inl (r b)
  have on : On (R ∪ 𝓑.sites) (Y.sections m (D + 1)) := Class.finsetInf _ fun b _ => Blocks.class_preimage graph (Class.pow _ (mark b))
  have sols {y} : y ∈ T.sols X (m * β) ↔ u y ∈ Y.sections m (D + 1) := by simp [T.mem_sols o, whole, cut (r _) p, mem_sections, mem_sols, e]
  have unit : rk V = T.unit * β := by
    have := u.rk_image_eq ⊤ inj
    rw [← Lin.Map.range, range, ← whole, T.rk_whole, w, rk_pow, Nat.card_fin] at this
    exact mul_left_cancel₀ (by positivity) (this.trans (by ring))
  have n : rk V ≠ 0 := unit ▸ (mul_pos T.unit_pos pos).ne'
  refine ⟨mul_left_cancel₀ T.unit_pos.ne' ?_, fun {a} top t => ?_⟩
  · rw [← w, ← rk_sols T o, ← u.rk_image_eq _ inj, show T.sols X (m * β) = u.preimage (Y.sections m (D + 1)) by ext; simp [sols], u.image_preimage, range,
      inf_comm, rk_inf_pow (On.indep_compl on v), unit]; ring
  have ours : On R (step 𝓦.toMatrices X (m * β) a t) := on_step r
  have theirs := Y.class_step graph mark m a D
  have jet {Z} (o : On R Z) {y} : T.cut a β y ∈ Z ↔ (fun _ => (aff a 1 • poly 𝓑 (u y)).val 0) ∈ Z := by
    simpa [obeys_iff_jet (On.mono o sub) one_ne_zero] using cut o one_pos a y
  constructor <;> refine fun l => le_of_inf_le (fun x h => ?_) v (by simp only [compl_compl, theirs, On.inl ours]) (by simp only [compl_compl, theirs, On.inl ours]) n
  · rw [← Lin.Sub.pow_unit V, Blocks.Line.step, Blocks.image, Lin.Sub.map_map,
      ← map_inf_pow (On.indep_compl (Class.inf _ (Blocks.class_plot graph) (Class.comap _ on)) v)] at h
    obtain ⟨z, ⟨⟨plot, s⟩, v⟩, rfl⟩ := h
    obtain ⟨y, -, e⟩ := Lin.Map.mem_image.1 (range.ge (Lin.Sub.mem_pow.2 fun j => Lin.Sub.mem_pow.1 v (.inl j)))
    simpa [← congrFun (Blocks.mem_plot.1 plot), e] using (jet ours).1 <| jets_le_step T o top pos.le T.width_pos.le (by rw [w]; push_cast; linarith) <|
      Lin.Map.mem_image.2 ⟨y, ⟨sols.2 (by simpa [e] using s), by simp [whole]⟩, rfl⟩
  have valued {Z} (o : On 𝓑.sitesᶜ Z) (h : x ∈ Z) := smul_valued ((poly_valued (x := fun _ : Fin 1 => x ()) o).2 (Lin.Sub.mem_pow.2 fun _ => h)) (back a 1)
  have v' : On 𝓑.sitesᶜ V := On.mono v (by simp)
  obtain ⟨z, k⟩ := exists_poly (below_mono (aff_below (poly_below (𝓜 := 𝓑) fun _ : Fin 1 => x ()) (-a / 1) 1⁻¹) D.succ_pos)
  obtain ⟨y, -, rfl⟩ := Lin.Map.mem_image.1 (range.ge ((poly_valued v').1 (k ▸ valued v' h.2)))
  have at_a : (aff a 1 • poly 𝓑 (u y)).val 0 = x () := by rw [k, aff_back one_ne_zero]; rfl
  obtain ⟨z, s, e⟩ := Lin.Map.mem_image.1 <| step_le_jets T o top pos.le (by rw [w]; push_cast; linarith) le_rfl
    ⟨(jet ours).2 (by rw [at_a]; exact h.1), T.cut_mem_low a β y⟩
  refine mem_step.2 ⟨_, mem_sections.1 (sols.1 s.1), poly_below _, ?_⟩
  simpa [smul_sub, at_a, funext_iff, sub_eq_zero] using (jet (y := z - y) (Class.bot _)).1 (by simp [e])

instance : HasBlocks where
  out {τ _ _ _ _ _} 𝓦 β _ pos c := by
    have len : IsLen (fun i : τ => Blocks.size ⌊β * τ.N i⌋₊) β := by simpa [Blocks.size_eq] using (IsLen.floor pos.le).add (.const 1)
    obtain ⟨B, d, one⟩ := exists_chart 𝓦.toMatrices (ι := fun i => Fin (Blocks.size ⌊β * τ.N i⌋₊)) (by simpa using poly_of_tendsto len.2)
      (.of_forall fun _ => ⟨0, Blocks.size_pos _⟩) c
    have h := @compare _ _ _ _ _ _ _ _ len 𝓦 pos B one
    refine ⟨blocks len 𝓦 pos B one, d, B.sites.finite_toSet, fun _ => rfl, rfl, fun {_ Y m} D e p => ?_, fun e p top => ((h _ e p).2 top _).1, fun e p top => ((h _ e p).2 top _).2⟩
    cases D
    exacts [by simp [count_of_nonpos, le_antisymm (by simpa using rk_le_card (Y.sections m 0)) (rk_nonneg (Y.sections m 0))], (h _ e p).1]

end Maass.Legs.Exact
