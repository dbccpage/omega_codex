import Gln.GaussianModel.Varieties.Pascal.Liouville
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.MeanOverPlaces
import Gln.GaussianModel.Foundations.Integers.LargePrimesUnramified

noncomputable section

namespace GaussianVarieties.Pascal
open GaussianFoundations GaussianFoundations.Sheaf GaussianFoundations.Places GaussianFoundations.Integers Filter Topology MeasureTheory RankTwoForms.Planes Lin.Sub
open Maass (Scale AllFields)
open GaussianFoundations.Motives (Qbar)
export Maass.Reduction.ValuationRanks.Valuations (HasValue)

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] {W : AllFields τ L} {ι κ : Type} [Finite ι] [Finite κ] {E V : L.Div} {u : L.Map Unit Unit}

theorem height_map {F : L.Sheaf ι} (f : Mat ι κ) (h : ∀ x ∈ sat F, f.app x = 0 → x = 0) : height (F.map f) = height F := by
  rw [← height_exact f F, show F ⊓ ker f = ⊥ from sat_eq_bot.1 (bot_unique fun x => by simpa using h x)]; simp

theorem eq_zero_of_graph (x) (a : x ∈ u.graph) (b : Mat.fst.app x = 0) : x = 0 := by
  rw [Mat.pull_app] at b; rw [Lin.Map.mem_graph, b, map_zero, eq_comm] at a; simp_all [funext_iff]

variable [Places L] {v : L.Place} {x y : τ → Qbar}

theorem exact_val (v : L.Place) : Exact (constants L) (val v) := fun _ _ _ _ f _ => val_map v f

theorem exists_rel (h : u.Mor 0 fun _ => E - V) (e : 0 ≤ E) (p : 0 ≤ V) (away : image v (ideal E) = ⊤) (x) : ∃ y ∈ image v (ideal V), (val v u.graph).Rel x y := by
  replace h : u.Mor (fun _ => -E) fun _ => -V := (h.add_const (-E)).mono (by simp) (by simp)
  let F := sheaf u.graph ⊓ ideals (Sum.elim (fun _ => E) fun _ => V)
  have s : sat F = u.graph := by simp [F, h.bundle_graph₃]
  have le : F ≤ (ideal E).prod (ideal V) := fun _ m => by simpa [ideals, Unique.forall_iff] using (mem_inf.1 m).2
  have : F.map .fst = ideal E := (map_le_iff.2 (le.trans inf_le_left)).eq_of_not_lt fun l => (height_lt l (by simp [s])).ne' <| by
    rw [height_map _ (s ▸ eq_zero_of_graph), height_ideal e]
    refine (Core.height_sheaf_inf_box (by simp [e, p]) h.bundle_graph₃).trans (neg_eq_iff_eq_neg.2 (.trans ?_ (h.deg_eq.trans (by simp [deg_const]))))
    congr; ext1 (_ | _) <;> rfl
  obtain ⟨y, m⟩ := mem_map_fst.1 (show x ∈ (image v F).map .fst by rw [← image_map, this, away]; trivial)
  exact ⟨y, (mem_prod.1 (((image v).mono le).trans_eq (Lax.map_prod ..) m)).2, s ▸ image_le_val v F m⟩

theorem exists_value (h : u.Mor 0 fun _ => E) (e : 0 ≤ E) (away : image v (ideal E) = ⊤) : ∃ u', HasValue (val v) u u' := by
  have total : (val v u.graph).map .fst = ⊤ := top_unique fun x _ => mem_map_fst.2 ((exists_rel (V := 0) (by simpa) e le_rfl away x).imp fun _ => And.right)
  have := rk_exact .fst (val v u.graph)
  simp [total] at this
  exact ⟨_, (Lin.Map.graph_ofGraph _ total (bot_unique fun y m => by simpa [funext_iff] using this.le (x := Sum.elim 0 y) (by simpa [funext_iff] using m))).symm⟩

theorem hasValue_zero (h : u.Mor 0 fun _ => E - V) (e : 0 ≤ E) (p : 0 ≤ V) (away : image v (ideal E) = ⊤) (zero : image v (ideal V) = ⊥) : HasValue (val v) u 0 :=
  .of_ge fun x => by simpa [zero] using exists_rel h e p away x

theorem eq_bot_or_top {Ω : Lin} [Tensor Ω] {X : Ω.Sub Unit} (o : On ∅ X) : X = ⊥ ∨ X = ⊤ :=
  (eq_zero_or_one_of_sq_eq_self (x := rk X) (by simpa [sq] using (On.indep o o (by simp)).rk_inf.symm)).imp rk_eq_zero.1
    fun e => eq_of_le_of_rk_le le_top (by simp [e])

theorem hasValue_zero_iff : HasValue (val v) u 0 ↔ (val v u.graph).map .snd = ⊥ :=
  ⟨fun h => by rw [h, ← relImage_top]; exact Lin.Map.image_zero _, fun h => .of_le fun x _ r => (mem_bot.1 (h.le (mem_map_snd.2 ⟨x, r⟩))).symm⟩

variable (W v) in
def Remote : Prop := ∀ ⦃u : L.Map Unit Unit⦄, Tame W u → ∃ u', HasValue (val v) u u'

theorem Tame.num (h : Adm x) : Tame W (num W x) := .act _ (entries_smul h)

theorem Remote.zero_mul (r : Remote W v) (a : Adm x) (b : Adm y) :
    HasValue (val v) (num W fun i => x i * y i) 0 ↔ HasValue (val v) (num W x) 0 ∨ HasValue (val v) (num W y) 0 := by
  obtain ⟨f, p⟩ := r (.num a); obtain ⟨g, q⟩ := r (.num b)
  have e := p.comp q
  rw [num_mul a b]
  refine ⟨fun h => (eq_bot_or_top (Class.map _ (on_val v (Frame.on_scalar _ b)))).symm.imp (fun t => ?_) hasValue_zero_iff.2, ?_⟩
  · convert p; ext1 w
    obtain ⟨z, m⟩ := mem_map_snd.1 (t.ge (mem_top (x := w)))
    exact q.rel.1 m ▸ DFunLike.congr_fun (h.unique e) z
  · rintro (h | h)
    · simpa [p.unique h] using! e
    · simpa [q.unique h] using! e

theorem EventuallyCoprime.exists_place {m : τ → ℕ} {b} (h : EventuallyCoprime m b) (pos : 0 < b) : ∃ v : L.Place, Remote W v ∧ HasValue (val v) (num W (m ·)) 0 := by
  have mor : (num W (m ·)).Mor 0 _ := Frame.mor_act _ (entries_smul h.size)
  let J := (sheaf (num W (m ·)).graph).map .snd
  have inj : Function.Injective (num W (m ·)) := h.injective (α := Unit)
  have full : sat J = ⊤ := by simpa [J, mor.bundle_graph₃, ← relImage_top] using! (Lin.Map.injective_iff_surjective _ rfl |>.trans (Lin.Map.surjective_iff _)).1 inj
  have size {D} (z : 0 ≤ D) : height (J ⊓ ideal D) = ddeg D - deg (Sum.elim (fun _ => D) 0) (num W (m ·)).graph := by
    rw [← map_inf_comap, height_map, show (ideal D).comap .snd = ideals (Sum.elim (0 : Unit → _) fun _ : Unit => D) by ext; simp [ideals, Unique.forall_iff], ideals,
      Core.height_sheaf_inf_box (by simpa) mor.bundle_graph₃, show (fun i => -Sum.elim (0 : Unit → _) (fun _ : Unit => D) i) = fun i : Unit ⊕ Unit => Sum.elim (fun _ => D) 0 i + -D by
        ext1 (_ | _) <;> simp, deg_add_const]
    · simp [sub_eq_add_neg]
    simp +contextual [mor.bundle_graph₃, Lin.Map.mem_graph]
    intro x a b; rw [b, map_eq_zero_iff _ inj] at a; simp_all [funext_iff]
  have large {D} (z : 0 ≤ D) (o : Ordinary W D) : ddeg D + b ≤ height (J ⊓ ideal D) := by
    have := h.deg_le (W := W) (T := Sum.elim (fun _ => D) 0) (C := 0) (D := D) mor.bundle_graph₃ (by simpa) mor_fst mor_snd fun _ m => by simpa using! (Lin.Map.mem_graph.1 m).symm
    rw [show _ ⊓ Lin.Map.ker _ = ⊥ from bot_unique fun x m => eq_zero_of_graph x m.1 (by simpa using (mem_inf.1 m).2)] at this
    simp at this; linarith [size z]
  have small : height J ≤ b := by
    have := deg_mono (D := Sum.elim 0 fun _ => b • W.infty) (D' := fun _ => b • W.infty)
      (Sum.forall.2 ⟨fun _ => (zero_smul ℝ _).ge.trans (smul_infty_le pos.le), fun _ => le_rfl⟩) (num W (m ·)).graph
    have e := size le_rfl
    simp [mor.deg_eq, deg_const, ← Pi.zero_def] at this e; linarith
  have lies : Sheaf.Lies ∅ J := Class.map _ (lies_sheaf (Frame.on_scalar _ h.adm))
  obtain ⟨v, zero⟩ : ∃ v, image v J = ⊥ := by
    by_contra! n
    have hidden := hiddenPart_sup (I := J) (I' := J) ⟨∅, lies, Lies.mono lies (by simp)⟩
    have : locLen J =ᵐ[volume] 0 := .of_forall fun v => integral_eq_zero_of_ae <| .of_forall fun a => sub_eq_zero.2 <| (corank_le_tail ..).antisymm' <|
      (tail_le_share ..).trans (by simp [share, sheafCorank, full, (eq_bot_or_top (Places.on_image (v := v) lies)).resolve_left (n v)])
    have l := large le_rfl .zero
    simp [sheafCorank, full, hid, integral_congr_ae this] at hidden l; linarith
  refine ⟨v, fun u ⟨D, o, k⟩ => ?_, hasValue_zero_iff.2 (by simpa [J, mor.bundle_graph₃] using zero)⟩
  obtain ⟨D, o, z, l⟩ := o.exists_nonneg
  have : J ⊔ ideal D = ⊤ := le_top.eq_of_not_lt fun l => by
    have := height_lt l (by simp); rw [height_top] at this; linarith [height_sup_add_inf J (ideal D), height_ideal z, large z o]
  exact exists_value (k.mono (by simp) fun _ => l) z (by simpa [zero] using congrArg (image v ·) this)

end GaussianVarieties.Pascal
