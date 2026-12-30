import Gln.GaussianModel.MaassForms.Classes.Hull.DirectImages

noncomputable section
namespace Maass.Product
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function
open Hull

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {ι : Type} [DecidableEq ι] {V : Product Ω ι} {s : Finset ι} {N A B : Ω.Sub Unit} {a : ι → ℝ} {i : ι}
  {Λ η : ℝ} {T : Frame Ω (V.curve i).G (V.curve i).P} {α : Profile (V.curve i).G} {E : Divisor (V.curve i).G (V.curve i).P}

namespace Hull

variable (V i T α E) in
structure Fills : Prop where
  mem : T ∈ V.frames i
  div : (V.ground i).Div E
  mass : E.mass + α.mass = T.width
  pos : 0 < α.mass

namespace Fills
variable (h : Fills V i T α E)
include h

theorem var_div : (V.var i).Div E := fun y n =>
  have := (V.curve i).rich; Curve.Ground.Le.rational (F := V.ground i) ⟨V.const_le_var i, V.frames_subset i⟩ (h.div y n)

theorem const : V.const (T.K E) := Curve.Ground.const_K (F := V.ground i) h.mem h.div

theorem rk_eq : rk (T.K E) = T.unit * α.mass := by rw [T.rk_K, ← h.mass]; simp [h.pos.le]

theorem inf_eq : T.K (α.about (V.pt i)) ⊓ T.K E = ⊥ := by
  rw [← T.K_add (E := α.about (V.pt i)) ((V.var i).disjoint_about h.var_div α), T.K_eq_bot, ← h.mass]; simp [add_comm]

theorem excess_kernel_about_eq : exc (T.K 0) (T.K (α.about (V.pt i))) = T.unit * α.mass := by
  have := h.mass; have := h.pos; have := E.mass_nonneg
  rw [excess_of_ge₂ (T.K_le _), T.rk_K_of_le (by simp; linarith), T.rk_K_of_le (by simp; linarith)]; simp; ring

theorem sup_eq : T.K (α.about (V.pt i)) ⊔ T.K E = T.K 0 := eq_of_le_of_rk_le (sup_le (T.K_le _) (T.K_le _)) <| by
  have := rk_sup_add_inf (T.K (α.about (V.pt i))) (T.K E)
  rw [h.inf_eq, h.rk_eq, ← h.excess_kernel_about_eq, excess_of_ge₂ (T.K_le _), rk_bot] at this; linarith

theorem kernel (o : On T.sitesᶜ A) : T.K E ⊓ (A ⊔ T.K (α.about (V.pt i))) = T.K E ⊓ A := by
  have := kernel_inf_sup (S := T.sites) (N := T.K E) (A := T.K (α.about (V.pt i))) (M := ⊤) (B := A) (by apart) (by apart) (by apart) o
  rw [inf_comm (T.K E) (T.K _), h.inf_eq] at this; simpa [sup_comm] using this

theorem hullOn_eq (n : V.const N) (l : 0 ≤ Λ) (o : On T.sitesᶜ N) (o' : On T.sitesᶜ A) :
    V.hullOn s (N ⊓ T.K E) (A ⊔ T.K (α.about (V.pt i))) a Λ = T.unit * α.mass * V.hullOn s N A a Λ := by
  rw [hullOn_congr (A' := A) (Class.inf _ n h.const) l (by simp only [inf_assoc, h.kernel o']), hullOn_inf_const n l h.const (by apart) (by apart), h.rk_eq]

theorem hilbertOn_eq (n : V.const N) (x : V.field A) (o : On T.sitesᶜ N) (o' : On T.sitesᶜ A) :
    V.hilbertOn s (N ⊓ T.K E) (A ⊔ T.K (α.about (V.pt i))) a = T.unit * α.mass * V.hilbertOn s N A a := by
  rw [hilbertOn_congr (A' := A) (by simp only [inf_assoc, h.kernel o']), hilbertOn_inf_const n x h.const (by apart) (by apart), h.rk_eq]

end Fills

theorem exists_fills (m : T ∈ V.frames i) (w : 0 < T.width) :
    ∃ S, Divisor.Uniform S ∧ 0 ∈ S ∧ ∀ᶠ α in thin _, ∃ E ∈ S, Fills V i T α E := by
  obtain ⟨E, d, e, -⟩ := (V.ground i).exists_div 0 zero_le_one
  refine ⟨_, (Divisor.Uniform.of_finite (Set.finite_singleton E)).smul T.width, ⟨0, w.le, E, rfl, by ext; simp⟩, ?_⟩
  filter_upwards [thin_mass_pos, tendsto_mass_thin.eventually_le_const w] with α p l
  exact ⟨_, ⟨T.width - α.mass, by simp, E, rfl, rfl⟩, m, d.smul _, by simp [e, l], p⟩

theorem thin_transport (m : T ∈ V.frames i) (w : 0 < T.width) (h : i ∈ s) (p : 0 < a i) (q : 0 < η) :
    ∀ᶠ α in thin _, ∃ E, Fills V i T α E ∧ ∀ N B : Ω.Sub Unit, V.const N → On T.sitesᶜ N → V.field B → T.K (α.about (V.pt i)) ≤ B →
      |V.hilbertOn s (N ⊓ T.K 0) B a - V.hilbertOn s (N ⊓ T.K E) B (a + Pi.single i (T.width - α.mass))| ≤ η * (T.unit * α.mass) := by
  have := (V.curve i).rich
  obtain ⟨s, k, rfl⟩ : ∃ t, i ∉ t ∧ insert i t = s := ⟨_, s.notMem_erase i, s.insert_erase h⟩
  obtain ⟨S, u, z, fill⟩ := exists_fills m w
  obtain ⟨δ, d0, small⟩ := exists_pos_mul_lt q (room s a)
  filter_upwards [fill, Curve.excess_move_zeros_le (C := (V.curve i).out) u (2 * T.width + a i) d0, tendsto_mass_thin.eventually_le_const p] with α ⟨E, e, f⟩ mul l
  refine ⟨E, f, fun N B n o y le => ?_⟩
  obtain ⟨R, c, _, _⟩ := Sys.exists_sites N B
  obtain ⟨T', m', w', d⟩ := V.exists_frame i (a i + E.mass) (c.union T.countable)
  have dT : Disjoint T.sites T'.sites := by apart
  have := f.const; have := f.mass; have := f.pos; have := E.mass_nonneg; have := T.unit_pos; have u' := T'.unit_pos; have := room_nonneg (s := s) (a := a)
  have : V.const (T'.K E) := Curve.Ground.const_K (F := V.ground i) m' f.div
  have key {P Q : Ω.Sub Unit} (_ : V.const P) (_ : V.const Q) (_ : On (T.sites ∪ T'.sites) P) (_ : On (T.sites ∪ T'.sites) Q)
      (h : exc P (Q ⊔ T.D T' α) ≤ T.unit * T'.unit * (δ * α.mass + (2 * T.width + a i) * (α.mass - α.mass))) :
      V.hilbertOn s (N ⊓ P) ((V.var i).Γ T' B) a - V.hilbertOn s (N ⊓ Q) ((V.var i).Γ T' B) a ≤ η * (T.unit * α.mass) * T'.unit := by
    have := T.on_D T' α
    have le : T.D T' α ≤ (V.var i).Γ T' B := (V.var i).Γ_K (V.frames_subset i m') (V.frames_subset i m) dT.symm α ▸ (V.var i).Γ_mono T' le
    grw [hilbertOn_le_add (N := N ⊓ P) (N' := N ⊓ Q) (by inside) (by inside) (by inside)
      (Class.inf _ n (Curve.Ground.const_D (F := V.ground i) m m' dT α)) (inf_le_right.trans le), ← Indep.inf_sup (by apart) (by apart), excess_inf_inf, h, ← small]
    simp; linarith
  replace mul := mul T m.1 T' m'.1 dT (by linarith)
  rw [hilbertOn_insert (T := T'.sub E) (by inside) y k (Curve.Ground.sub_mem (F := V.ground i) m' f.div) (by simp [w']) (by apart) (by apart),
    hilbertOn_insert (by inside) y k m' (by simp; linarith) (by apart) (by apart),
    hilbertOn_congr_width (a := a + _) (b := a) (by inside) (by inside) fun j h => by simp [ne_of_mem_of_not_mem h k],
    (V.var i).Γ_sub (V.frames_subset i m') (dom y (by apart)) f.var_div, hilbertOn_congr (A := _ ⊓ _) (A' := (V.var i).Γ T' B) (by simp; order)]
  simp only [Frame.sub_K, add_zero, Frame.sub_unit, inf_comm (T'.K _), inf_assoc]
  rw [← sub_div, abs_div, abs_of_pos u', div_le_iff₀ u', abs_sub_le_iff]
  exact ⟨key (by inside) (by inside) (by apart) (by apart) (mul 0 z E e E e 0 z (by simp) _ ⟨f.pos.le, le_rfl⟩ f.mass.le (by simp; linarith)),
    key (by inside) (by inside) (by apart) (by apart) (mul E e 0 z 0 z E e (by simp) _ ⟨f.pos.le, le_rfl⟩ (by simp; linarith) (by linarith))⟩

theorem thin_value (T : Frame Ω (V.curve i).G (V.curve i).P) {S} (u : Divisor.Uniform S) (q : 0 < η) :
    ∀ᶠ α in thin _, ∀ E ∈ S, Fills V i T α E → ∀ s a, i ∉ s → T.width = a i →
    ∀ N B : Ω.Sub Unit, V.const N → On T.sitesᶜ N → V.fieldOn (s : Finset ι) B → B ≤ N ⊓ T.K 0 →
      α.mass * (V.sectionRankOn s B a - η * T.unit * rk N * room s a) ≤ V.sectionRankOn (insert i s) ((B ⊔ T.K (α.about (V.pt i))) ⊓ T.K E) a := by
  filter_upwards [(V.curve i).out.le_h0_value u T.width q] with α h E mem f s a k w N B n o y l
  have m := f.mem; have := f.const
  induction s using Finset.induction generalizing N B with
  | empty =>
    obtain ⟨T', m', w', o'⟩ := V.exists_frame_off i (a i) ((B ⊔ T.K (α.about (V.pt i))) ⊓ T.K E)
    rw [sectionRankOn_insert k m' w' (by inside) o', sectionRankOn_empty, sectionRankOn_empty, (V.var i).rk_Γ (V.frames_subset i m') (dom (by inside) o')]
    simpa [T'.unit_pos.ne', w, w'] using h (V.var i) T (V.frames_subset i m) le_rfl E mem f.var_div f.mass Unit B N (V.fieldOn_le_const (by simp) y)
      (V.const_le_var i n) o (by simpa using l)
  | insert j s k' ih =>
    obtain ⟨R, c, _, _⟩ := Sys.exists_sites N B
    obtain ⟨T', m', w', d⟩ := V.exists_frame j (a j) (c.union T.countable)
    have le := (V.var j).Γ_mono T' l
    have le' := (V.var j).Γ_mono T' (le_sup_left (a := B) (b := T.K (α.about (V.pt i))))
    have le'' := (V.var j).Γ_mono T' (le_sup_right (a := B) (b := T.K (α.about (V.pt i))))
    rw [Γ_const (A := N ⊓ _) m' (by inside) (by apart), Lin.Sub.pow_unit] at le
    rw [Γ_const m' (V.fieldOn_K m (by grind) α) (by apart), Lin.Sub.pow_unit] at le''
    rw [Finset.insert_comm, sectionRankOn_insert k' m' w' (by inside) (by apart), sectionRankOn_insert (by grind) m' w' (by inside) (by apart), le_div_iff₀ T'.unit_pos]
    refine le_trans ?_ ((ih (by grind) (N ⊓ T'.K 0) ((V.var j).Γ T' B) (by inside) (by apart)
      (V.fieldOn_mono (by simp) (V.fieldOn_Γ m' y (by apart))) (by order)).trans (sectionRankOn_mono (by inside) (by inside) ?_))
    · rw [Indep.rk_inf (by apart), rk_frame, room_insert k', w']; field_simp [T'.unit_pos.ne']; rfl
    · have e := f.kernel (A := T'.K 0) (by apart)
      have e' := sup_inf_assoc_of_le (T.K (α.about (V.pt i))) (le.trans inf_le_right)
      rw [Γ_inf_const m' (by inside) (by inside) (by apart) (by apart)]; clear ih h; order

end Hull

variable (m : T ∈ V.frames i) (w : 0 < T.width) (n : V.const N) (o : On T.sitesᶜ N) (o' : On T.sitesᶜ A)
include m w n o o'

theorem tendsto_hullOn_insert (k : i ∉ s) (e : T.width = a i) (l : 0 ≤ Λ) :
    Tendsto (fun α : Profile _ => V.hullOn s (N ⊓ T.K 0) (A ⊔ T.K (α.about (V.pt i))) a (Λ / α.mass) / T.unit) (thin _)
      (𝓝 (V.hullOn (insert i s) N A a Λ)) := by
  have u := T.unit_pos
  refine tendsto_order.2 ⟨fun r h => ?_, fun r h => ?_⟩
  · obtain ⟨η, q, small⟩ := exists_pos_mul_lt (sub_pos.2 h) (rk N * room s a)
    obtain ⟨S, uni, -, fill⟩ := exists_fills m w
    filter_upwards [fill, thin_value T uni q] with α ⟨E, mem, f⟩ val
    have p := f.pos; have := f.const
    refine (lt_sub_comm.1 small).trans_le ((le_div_iff₀ u).2 (le_hullOn' (by inside) (by positivity) fun B y le => ?_))
    have K := V.fieldOn_K (R := (insert i s : Finset ι)) m (by simp) α
    have y' := V.fieldOn_mono (Finset.coe_subset.2 (s.subset_insert i)) y
    have h := hullOn_le (N := N ⊓ T.K E) (A := A ⊔ T.K (α.about (V.pt i))) (a := a) (by inside) l (Class.sup _ y' K)
    have z := f.kernel o
    grw [f.hullOn_eq n l o o', hilbertOn_eq (by inside) (by inside), excess_sup_le₂, excess_eq_zero₂.2 le_sup_right,
      show N ⊓ T.K E ⊓ (B ⊔ T.K (α.about (V.pt i))) = (B ⊔ T.K (α.about (V.pt i))) ⊓ T.K E by order,
      ← val E mem f s a k e N B n o y le, Indep.rk_inf (by apart), f.rk_eq, room_insert k] at h
    rw [hilbertOn_eq (by inside) (by inside), inf_of_le_right le, Indep.rk_inf (by apart), rk_frame, e]
    field_simp; linarith
  · obtain ⟨B, y, off, h⟩ : ∃ B, V.fieldOn (insert i s : Finset ι) B ∧ On T.sitesᶜ B ∧ V.hilbertOn (insert i s) N B a + Λ * exc B A < r := by
      contrapose! h
      refine le_hullOn fun B y => ?_
      obtain ⟨g, f, k⟩ := exists_perm_off_family T.countable (X := ![N, A]) (Fin.forall_fin_two.2 ⟨o, o'⟩) fun _ : Unit => B
      have h := h _ (SubField.perm_mem _ g y) (k ())
      rw [← show perm g N = N from f 0, ← show perm g A = A from f 1, hilbertOn_perm n (by inside)] at h; simpa using h
    have t := (((V.var i).tendsto_jets_Γ (V.frames_subset i m) (dom (Hull.field_of_fieldOn y) off)).const_mul Λ).eventually_lt_const
      ((mul_zero Λ).trans_lt (sub_pos.2 h))
    filter_upwards [t, thin_mass_pos] with α t p
    have j := T.jets_triangle off o' (α.about (V.pt i)) ((V.var i).Γ T B)
    rw [Frame.jets, div_le_iff₀ u, Divisor.mass_about] at j
    rw [hilbertOn_insert n (by inside) k m e o off, inf_comm, var_pt] at t
    grw [hullOn_le (by inside) (by positivity) (V.fieldOn_mono (by simp) (V.fieldOn_Γ m y off)),
      ← show T.mark (α.about (V.pt i)) A ≤ A ⊔ T.K (α.about (V.pt i)) by simp only [Frame.mark, Lin.Sub.pow_unit]; order, j]
    convert lt_sub_iff_add_lt.1 t using 1; field_simp; ring

end Maass.Product
