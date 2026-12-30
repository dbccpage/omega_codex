import Gln.GaussianModel.MaassForms.Classes.Hull.Defs
import Gln.GaussianModel.MaassForms.Classes.Product.Sections
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

noncomputable section
namespace Maass.Product
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {ι ι' κ μ : Type} [Finite κ] [Finite μ] {V : Product Ω ι} {s : Finset ι} {A B N : Ω.Sub κ} {Q : Ω.Sub Unit}
  {a b : ι → ℝ} {i : ι} {R : Set ι} {T : Frame Ω (V.curve i).G (V.curve i).P}

namespace Hull

theorem field_of_const (h : V.const A) : V.field A := V.const_le h
theorem field_of_fieldOn (h : V.fieldOn R A) : V.field A := V.fieldOn_le R h
theorem fieldOn_of_const (h : V.const A) : V.fieldOn R A := V.const_le_fieldOn R h
theorem field_K (m : T ∈ V.frames i) (α : Profile _) : V.field (T.K (α.about (V.pt i))) := V.fieldOn_K m (Set.mem_univ i) α

scoped macro "inside" : tactic => `(tactic| (in_class <;> with_reducible first
  | exact field_Γ _ _ _ | exact Hull.field_of_const ‹_› | exact Hull.fieldOn_of_const ‹_› | exact Hull.field_of_fieldOn ‹_› | exact Hull.field_K ‹_› _
  | exact const_K_zero _ ‹_› | exact Hull.field_of_const (const_K_zero _ ‹_›) | exact Hull.fieldOn_of_const (const_K_zero _ ‹_›)))

section
open Sites
variable {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {T : Frame Ω G P} {u : Ultrafilter Site}

theorem avoids_K (E) (h : ¬Hits u T.sites) : Avoids u (T.K E) := (hits_or_avoids_of_on (T.on_K E)).resolve_left h
grind_pattern avoids_K => Avoids u (T.K E)

theorem avoids_Γ (v : C.Var) (h : ¬Hits u T.sites) : Avoids u A → Avoids u (v.Γ T A) :=
  fun ⟨_, n, o⟩ => ⟨_, fun m => (Ultrafilter.union_mem_iff.1 m).elim h n, v.on_Γ T o⟩
grind_pattern avoids_Γ => Avoids u (v.Γ T A)
end

scoped macro "apart" : tactic => `(tactic| sites using [usr avoids_K, usr avoids_Γ, = Frame.sub_sites])

variable (V) in
theorem exists_frame₃ (i : ι) (w : ℝ) (A : Ω.Sub κ) (B : Ω.Sub μ) (Q : Ω.Sub Unit) :
    ∃ T ∈ V.frames i, T.width = w ∧ On T.sitesᶜ A ∧ On T.sitesᶜ B ∧ On T.sitesᶜ Q := by
  obtain ⟨_, c, o⟩ := exists_on A; obtain ⟨_, c', o'⟩ := exists_on B; obtain ⟨_, c'', o''⟩ := exists_on Q
  obtain ⟨T, m, e, d⟩ := V.exists_frame i w (c.union (c'.union c''))
  exact ⟨T, m, e, by sites, by sites, by sites⟩

theorem dom (x : V.field A) (o : On T.sitesᶜ A) : (V.var i).dom T A := V.dom_iff.2 ⟨x, o⟩

theorem Γ_const (m : T ∈ V.frames i) (c : V.fieldOn {i}ᶜ A) (o : On T.sitesᶜ A) : (V.var i).Γ T A = A ⊓ (T.K 0).pow κ :=
  (V.var i).Γ_const (V.frames_subset i m) c o

theorem Γ_inf (m : T ∈ V.frames i) (x : V.field A) (y : V.field B) (o : On T.sitesᶜ A) (o' : On T.sitesᶜ B) :
    (V.var i).Γ T (A ⊓ B) = (V.var i).Γ T A ⊓ (V.var i).Γ T B := (V.var i).Γ_inf (V.frames_subset i m) (dom x o) (dom y o')

theorem Γ_inf_const (m : T ∈ V.frames i) (x : V.field A) (c : V.fieldOn {i}ᶜ B) (o : On T.sitesᶜ A) (o' : On T.sitesᶜ B) :
    (V.var i).Γ T (A ⊓ B) = (V.var i).Γ T A ⊓ B := by
  rw [Γ_inf m x (by inside) o o', Γ_const m c o', inf_comm B, ← inf_assoc, inf_of_le_left ((V.var i).Γ_le T A)]

def room (s : Finset ι) (a : ι → ℝ) : ℝ := ∏ i ∈ s, max (a i) 0

theorem room_nonneg : 0 ≤ room s a := by unfold room; positivity
@[simp] theorem room_empty : room ∅ a = 1 := rfl
theorem room_insert [DecidableEq ι] (h : i ∉ s) : room (insert i s) a = max (a i) 0 * room s a := Finset.prod_insert h
theorem room_eq (p : 0 ≤ a) : room s a = ∏ i ∈ s, a i := Finset.prod_congr rfl fun i _ => max_eq_left (p i)

theorem rk_frame (T : Frame Ω (V.curve i).G (V.curve i).P) : rk (T.K 0) = T.unit * max T.width 0 := by simp [T.rk_K]

theorem h0List_cons {l : List ι} (n : (i :: l).Nodup) (m : T ∈ V.frames i) (w : T.width = a i) (x : V.field A) (o : On T.sitesᶜ A) :
    V.h0List a (i :: l) A = V.h0List a l ((V.var i).Γ T A) / T.unit := by
  induction l generalizing i A with
    (obtain ⟨T', ⟨m', w', o'⟩, eq⟩ : ∃ T', (T' ∈ V.frames i ∧ T'.width = a i ∧ On T'.sitesᶜ A) ∧
        ∀ l, V.h0List a (i :: l) A = V.h0List a l ((V.var i).Γ T' A) / T'.unit :=
       ⟨_, (V.exists_frame_off i (a i) A).choose_spec, fun _ => rfl⟩
     rw [eq])
  | nil =>
    simp [h0List, (V.var i).rk_Γ (V.frames_subset i m) (dom x o), (V.var i).rk_Γ (V.frames_subset i m') (dom x o'), w, w', T.unit_pos.ne', T'.unit_pos.ne']
  | cons j l ih =>
    obtain ⟨_, c, os⟩ := exists_on A
    obtain ⟨U, mu, e, d⟩ := V.exists_frame j (a j) (c.union (T.countable.union T'.countable))
    have key {T} (m : T ∈ V.frames i) (w : T.width = a i) (o : On T.sitesᶜ A) (d : Disjoint U.sites T.sites) :
        V.h0List a (j :: l) ((V.var i).Γ T A) / T.unit = V.h0List a (i :: l) ((V.var j).Γ U A) / U.unit := by
      rw [ih n.of_cons mu e (by inside) (by apart), ih (by grind) m w (by inside) (by apart), V.Γ_comm (by grind) mu m d x (by apart) o, div_right_comm]
    rw [key m w o (by apart), key m' w' o' (by apart)]

theorem h0List_perm {l l' : List ι} (p : l.Perm l') (n : l.Nodup) (x : V.field A) : V.h0List a l A = V.h0List a l' A := by
  induction p generalizing A with
  | nil => rfl
  | cons i _ ih => exact congrArg (· / _) (ih n.of_cons (V.field_Γ _ _))
  | trans p _ ih ih' => rw [ih n x, ih' (p.nodup n) x]
  | swap i j l =>
    obtain ⟨_, c, os⟩ := exists_on A
    obtain ⟨T, m, w, d⟩ := V.exists_frame i (a i) c
    obtain ⟨U, mu, e, d'⟩ := V.exists_frame j (a j) (c.union T.countable)
    rw [h0List_cons n mu e x (by apart), h0List_cons n.of_cons m w (by inside) (by apart), h0List_cons (by grind) m w x (by apart),
      h0List_cons (by grind) mu e (by inside) (by apart), V.Γ_comm (by grind) m mu (by apart) x (by apart) (by apart), div_right_comm]

end Hull

open Hull

@[simp] theorem sectionRankOn_empty (A : Ω.Sub κ) (a) : V.sectionRankOn ∅ A a = rk A := by simp [sectionRankOn, h0List]

theorem sectionRankOn_nonneg : 0 ≤ V.sectionRankOn s A a := by
  rw [sectionRankOn]
  induction s.toList generalizing A with
  | nil => exact rk_nonneg _
  | cons i l ih => exact div_nonneg ih (Frame.unit_pos _).le

theorem sectionRankOn_insert [DecidableEq ι] (h : i ∉ s) (m : T ∈ V.frames i) (w : T.width = a i) (x : V.field A) (o : On T.sitesᶜ A) :
    V.sectionRankOn (insert i s) A a = V.sectionRankOn s ((V.var i).Γ T A) a / T.unit := by
  rw [sectionRankOn, sectionRankOn, h0List_perm (Finset.toList_insert h) (Finset.nodup_toList _) x, h0List_cons (by simp [h, Finset.nodup_toList]) m w x o]

open scoped Classical in
theorem sectionRankOn_congr (x : V.field A) (e : ∀ i ∈ s, a i = b i) : V.sectionRankOn s A a = V.sectionRankOn s A b := by
  induction s using Finset.induction generalizing A with
  | empty => simp
  | insert i s h ih =>
    obtain ⟨T, m, w, o⟩ := V.exists_frame_off i (a i) A
    rw [sectionRankOn_insert h m w x o, sectionRankOn_insert h m (by grind) x o, ih (by inside) (by grind)]

theorem sectionRankOn_update [DecidableEq ι] (h : i ∉ s) (x : V.field A) (w) : V.sectionRankOn s A (update a i w) = V.sectionRankOn s A a := sectionRankOn_congr x (by grind)

section
open scoped Classical

theorem sectionRankOn_perm (g) (x : V.field A) : V.sectionRankOn s (perm g A) a = V.sectionRankOn s A a := by
  induction s using Finset.induction generalizing A with
  | empty => simp
  | insert i s h ih =>
    obtain ⟨T, m, w, o⟩ := V.exists_frame_off i (a i) A
    rw [sectionRankOn_insert h m w x o, sectionRankOn_insert (T := T.move g) h (Curve.Ground.move_mem (F := V.ground i) m g) w (V.field.perm_mem g x)
      (by rw [Frame.move_sites]; sites), Curve.Var.Γ_move, ih (by inside)]; rfl

theorem sectionRankOn_mono (x : V.field A) (y : V.field B) (l : A ≤ B) : V.sectionRankOn s A a ≤ V.sectionRankOn s B a := by
  induction s using Finset.induction generalizing A B with
  | empty => simpa using rk_mono l
  | insert i s h ih =>
    obtain ⟨T, m, w, o, o', -⟩ := exists_frame₃ V i (a i) A B ⊥
    rw [sectionRankOn_insert h m w x o, sectionRankOn_insert h m w y o']
    exact div_le_div_of_nonneg_right (ih (by inside) (by inside) (by gcongr)) T.unit_pos.le

theorem sectionRankOn_supermodular (x : V.field A) (y : V.field B) : V.sectionRankOn s A a + V.sectionRankOn s B a ≤ V.sectionRankOn s (A ⊔ B) a + V.sectionRankOn s (A ⊓ B) a := by
  induction s using Finset.induction generalizing A B with
  | empty => simp [rk_sup_add_inf]
  | insert i s h ih =>
    obtain ⟨T, m, w, o, o', -⟩ := exists_frame₃ V i (a i) A B ⊥
    simp (disch := in_class) only [sectionRankOn_insert h m w, ← add_div, Γ_inf m x y o o']
    refine div_le_div_of_nonneg_right ((ih (by inside) (by inside)).trans (add_le_add_left (sectionRankOn_mono (by inside) (by inside) ?_) _)) T.unit_pos.le
    exact sup_le (by gcongr; simp) (by gcongr; simp)

theorem sectionRankOn_exact (x : V.field A) (f : Mat κ μ) : V.sectionRankOn s A a ≤ V.sectionRankOn s (A ⊓ ker f) a + V.sectionRankOn s (A.map f) a := by
  induction s using Finset.induction generalizing A with
  | empty => simp [rk_exact]
  | insert i s h ih =>
    obtain ⟨T, m, w, o⟩ := V.exists_frame_off i (a i) A
    simp (disch := in_class) only [sectionRankOn_insert h m w, ← add_div, Γ_inf_const m x]
    exact div_le_div_of_nonneg_right ((ih (by inside)).trans (add_le_add_right (sectionRankOn_mono (by inside) (by inside) ((V.var i).map_Γ_le ..)) _)) T.unit_pos.le

theorem sectionRankOn_prod {B : Ω.Sub μ} (x : V.field A) (y : V.field B) : V.sectionRankOn s (A.prod B) a = V.sectionRankOn s A a + V.sectionRankOn s B a := by
  induction s using Finset.induction generalizing A B with
  | empty => simp
  | insert i s h ih =>
    obtain ⟨T, m, w, o, o', -⟩ := exists_frame₃ V i (a i) A B ⊥
    simp (disch := inside) only [sectionRankOn_insert h m w, add_div, (V.var i).Γ_prod (V.frames_subset i m) (dom x o) (dom y o'), ih]

theorem sectionRankOn_inf_pow (x : V.field A) (c : V.fieldOn (↑s)ᶜ Q) (d : Indep A Q) : V.sectionRankOn s (A ⊓ Q.pow κ) a = rk Q * V.sectionRankOn s A a := by
  induction s using Finset.induction generalizing A with
  | empty => simp [rk_inf_pow d, mul_comm]
  | insert i s h ih =>
    obtain ⟨T, m, w, o, -, o'⟩ := exists_frame₃ V i (a i) A A Q
    rw [sectionRankOn_insert h m w x o, sectionRankOn_insert h m w (by inside) (by apart), Γ_inf_const m x (Class.pow _ (V.fieldOn_mono (by simp) c)) o (by apart),
      ih (by inside) (V.fieldOn_mono (by simp) c) (by apart), mul_div_assoc]

theorem sectionRankOn_const (c : V.fieldOn (↑s)ᶜ A) : V.sectionRankOn s A a = room s a * rk A := by
  induction s using Finset.induction generalizing A with
  | empty => simp
  | insert i s h ih =>
    obtain ⟨T, m, w, o⟩ := V.exists_frame_off i (a i) A
    rw [sectionRankOn_insert h m w (by inside) o, Γ_const m (V.fieldOn_mono (by simp) c) o, sectionRankOn_inf_pow (by inside) (by inside) (by apart),
      ih (V.fieldOn_mono (by simp) c), room_insert h, rk_frame, w]
    field_simp [T.unit_pos.ne']

@[simp] theorem sectionRankOn_bot : V.sectionRankOn s (⊥ : Ω.Sub κ) a = 0 := by simp [sectionRankOn_const (Class.bot _)]

theorem Hull.h0_le (x : V.field A) (w) : (V.var i).h0 A w ≤ max w 0 * rk A := by
  obtain l | l := le_total w 0
  · simp [(V.var i).h0_of_nonpos A l, l]
  · simpa [(V.var i).h0_of_nonpos A le_rfl, l] using (V.var i).h0_le_add (A := A) (by simpa) l

theorem sectionRankOn_le (x : V.field A) : V.sectionRankOn s A a ≤ room s a * rk A := by
  induction s using Finset.induction generalizing A with
  | empty => simp
  | insert i s h ih =>
    obtain ⟨T, m, w, o⟩ := V.exists_frame_off i (a i) A
    have := T.unit_pos; have := room_nonneg (s := s) (a := a)
    grw [sectionRankOn_insert h m w x o, ih (by inside), (V.var i).rk_Γ (V.frames_subset i m) (dom x o), Hull.h0_le x, room_insert h, w]
    field_simp; rfl

theorem sectionRankOn_subset {r : Finset ι} (l : r ⊆ s) (x : V.fieldOn r A) : V.sectionRankOn s A a = room (s \ r) a * V.sectionRankOn r A a := by
  suffices ∀ t, Disjoint t r → V.sectionRankOn (t ∪ r) A a = room t a * V.sectionRankOn r A a by rw [← this _ Finset.sdiff_disjoint, Finset.sdiff_union_of_subset l]
  intro t d
  induction t using Finset.induction with
  | empty => simp
  | insert i t h ih =>
    obtain ⟨T, m, w, o⟩ := V.exists_frame_off i (a i) A
    rw [Finset.disjoint_insert_left] at d
    rw [Finset.insert_union, sectionRankOn_insert (by grind) m w (by inside) o, Γ_const m (V.fieldOn_mono (by simp [d]) x) o,
      sectionRankOn_inf_pow (by inside) (by inside) (by apart), ih d.2, room_insert h, rk_frame, w]
    field_simp [T.unit_pos.ne']

theorem sectionRankOn_restrict (f : ι' ↪ ι) (s : Finset ι') (x : V.fieldOn (.range f) A) : (V.restrict f).sectionRankOn s A (a ∘ f) = V.sectionRankOn (s.map f) A a := by
  induction s using Finset.induction generalizing A with
  | empty => simp
  | insert i s h ih =>
    obtain ⟨T, m, w, o⟩ := V.exists_frame_off (f i) (a (f i)) A
    rw [Finset.map_insert, sectionRankOn_insert (by simpa) m w (by inside) o, ← ih (V.fieldOn_mono Set.sdiff_subset (V.fieldOn_Γ m x o)), ← V.restrict_Γ f m x o]
    exact sectionRankOn_insert (V := V.restrict f) h m w (by simpa) o

end

theorem exists_sectionRankOn_eq [DecidableEq ι] (h : i ∈ s) (n : V.const N) (x : V.field A) (l : A ≤ N) : ∃ (N' A' : Ω.Sub κ) (c : ℝ), V.const N' ∧ V.field A' ∧
    A' ≤ N' ∧ 0 < c ∧ ∀ w, V.sectionRankOn s N (update a i w) = (V.var i).h0 N' w / c ∧ V.sectionRankOn s A (update a i w) = (V.var i).h0 A' w / c := by
  obtain ⟨s, k, rfl⟩ : ∃ t, i ∉ t ∧ insert i t = s := ⟨_, s.notMem_erase i, s.insert_erase h⟩
  clear h
  induction s using Finset.induction generalizing N A with
  | empty =>
    have {A : Ω.Sub κ} (x : V.field A) w : V.sectionRankOn (insert i ∅) A (update a i w) = (V.var i).h0 A w / 1 := by
      obtain ⟨T, m, rfl, o⟩ := V.exists_frame_off i w A
      rw [sectionRankOn_insert k m (by simp) x o]; simp [(V.var i).rk_Γ (V.frames_subset i m) (dom x o), T.unit_pos.ne']
    exact ⟨N, A, 1, n, x, l, one_pos, fun w => ⟨this (by inside) w, this x w⟩⟩
  | insert j s h ih =>
    obtain ⟨T, m, w, o, o', -⟩ := exists_frame₃ V j (a j) N A ⊥
    obtain ⟨N', A', c, n', x', l', p, e⟩ := ih (N := (V.var j).Γ T N) (by rw [Γ_const m (by inside) o]; inside) (V.field_Γ T A) (by gcongr) (by grind)
    refine ⟨N', A', c * T.unit, n', x', l', mul_pos p T.unit_pos, fun v => ?_⟩
    rw [Finset.insert_comm, sectionRankOn_insert (by grind) m (by grind) (by inside) o, sectionRankOn_insert (by grind) m (by grind) x o']
    simp [e v, div_div]

end Maass.Product
