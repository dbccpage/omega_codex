import Gln.GaussianModel.Ramanujan.Averaging.DescentVariety.Periodicity

namespace RamanujanBound.Average.Roots

open CategoryTheory Variety Function Stage

variable {k : Type} [Field k] {P : Variety k} [P.Integral] {B : P.Params} {R : Roots B} {n : ℕ} {I J : Ideal P.A} {G : Graph (horizontal B I) n}
  {C : Type} [SmallCategory C] [Abelian C] {M : (R.stage n).Sheaf C}

variable (R G) in
noncomputable abbrev jetIdeal (J : Ideal P.A) : Ideal (R.stage n).A := J.map (R.toBase n).ring ⊔ G.ideal.map (R.toProd n).ring

theorem le_of_pt_eq [P.Projective] {y w : (R.stage n).Point} (hy : G.ideal.map (R.toProd n).ring ≤ y.ideal) (l : y ≤ w) (hw : (R.toBase n).pt w ∈ horizontal B I)
    (e : (R.toBase n).pt w = (R.toBase n).pt y) : w ≤ y := by
  rw [Map.pt_comp, Map.pt_comp] at e
  have fst (a : R.Q.A) (m : (R.Q.fst _).ring a ∈ w.ideal) : (R.Q.fst _).ring a ∈ y.ideal :=
    R.Q.O.mem_of_proj_mem (S := y.ideal.comap (R.Q.fst _).ring) fun g => by
      rw [Ideal.mem_comap, ← Map.mem_pt _ (R.Q.O.proj_mem g a), ← R.π.eq_of_pt_eq (Map.pt_mono _ l) e, Map.mem_pt _ (R.Q.O.proj_mem g a),
        ← R.Q.O.proj_comm (R.stage n).O (R.Q.fst _).ring (e := (R.Q.fst _).deg) (fun _ _ e => congr($(e).1)) fun _ _ => (R.Q.fst _).map_mem]
      exact (R.stage n).O.proj_mem_of_mem m _
  let z : horizontal B I := ⟨_, hw⟩
  obtain ⟨i, hi⟩ := G.top_notMem z
  replace hi := mt (Map.mem_pt _ (Form.mem _)).2 hi
  have rel (j) : (R.toBase n).ring (G.top z i).val * (coord R.Q j).val - (coord R.Q i).val * (R.toBase n).ring (G.top z j).val ∈ y.ideal :=
    (y.isPrime.mem_or_mem (x := (R.toBase n).ring (G.bot z).val) (by convert hy (R.relation G z z j i) using 1; ring)).resolve_left
      fun m => G.bot_notMem z ((Map.mem_pt _ (Form.mem _)).2 (l m))
  have hc : (coord R.Q i).val ∉ w.ideal := fun m =>
    let ⟨j, hj⟩ := exists_coord w
    w.isPrime.mul_notMem hi hj ((Submodule.sub_mem_iff_left _ (w.ideal.mul_mem_right _ m)).1 (l (rel j)))
  refine le_of_forms fun s m => ?_
  obtain ⟨N, e⟩ := exists_scale (α := Ideal.Quotient.mk y.ideal)
    (β := (Ideal.Quotient.mk y.ideal).comp ((R.Q.fst _).ring.comp (ev (.id _) fun j => R.π.ring (G.top z j).val)))
    (c := Ideal.Quotient.mk _ ((R.toBase n).ring (G.top z i).val)) (d := Ideal.Quotient.mk _ (coord R.Q i).val)
    (fun a => by simp only [RingHom.comp_apply, ev_fst, RingHom.id_apply])
    (fun j => by simp only [RingHom.comp_apply, ev_coord, ← map_mul]; exact Ideal.Quotient.eq.2 (rel j)) s
  rw [RingHom.comp_apply, ← map_pow, ← map_pow (Ideal.Quotient.mk _), ← map_mul, ← map_mul, Ideal.Quotient.eq] at e
  have := fst _ ((w.isPrime.mem_or_mem ((Submodule.sub_mem_iff_right _ (w.ideal.mul_mem_left _ m)).1 (l e))).resolve_left
    (mt (w.isPrime.mem_of_pow_mem _) hc))
  exact (y.isPrime.mem_or_mem ((Submodule.sub_mem_iff_left _ (y.ideal.mul_mem_left _ this)).1 e)).resolve_left
    fun m => hi (w.isPrime.mem_of_pow_mem _ (l m))

theorem finiteOver_jetIdeal [P.Projective] {z : P.Point} (hz : Maximal (· ∈ horizontal B I) z) (m : ℕ) :
    FiniteOver (R.lines n) (R.jetIdeal G (z.ideal ^ m)) := by
  have pt {y} (h : y ∈ zeros _ (R.jetIdeal G (z.ideal ^ m)) ∧ Generic (R.lines n) y) : (R.toBase n).pt y = z :=
    have l : z.ideal ≤ ((R.toBase n).pt y).ideal := Ideal.IsPrime.le_of_pow_le ((Map.le_pt _).2 (le_sup_left.trans h.1))
    hz.eq_of_ge ⟨hz.1.1.trans l, (generic_lines y).1 h.2⟩ l
  exact fun y hy w hw ne l => ne (le_antisymm l (le_of_pt_eq (le_sup_right.trans hy.1) l (pt hw ▸ hz.1) (by rw [pt hy, pt hw])))

variable (h : R.Lies G M.el) [P.Homog J] (e : ∀ a b, ∀ x ∈ J, (R.res M).act a b x = 0)
include h e

theorem Lies.toBase_ring_smul_el_eq_zero : ∀ x ∈ J, ∀ m : M.el, (R.toBase n).ring x • m = 0 := by
  have : J ≤ (Module.annihilator _ M.el).comap (R.toBase n).ring := le_of_forms fun s hs => Module.mem_annihilator.2 <|
    h.smul_eq_zero fun g m hm => by
      obtain ⟨m, rfl⟩ := (GrMod.mem_deg ..).1 hm
      rw [← R.restrictionElements_of, ← LinearMap.map_smulₛₗ, GrMod.smul_of _ _ s.mem rfl, e _ _ _ hs, Functor.map_zero]
      exact (congrArg _ (map_zero _)).trans (map_zero _)
  exact fun x m => Module.mem_annihilator.1 (this m)

theorem Lies.isJets : IsJets (R.lines n) (R.jetIdeal G J) M := by
  have l : R.jetIdeal G J ≤ Module.annihilator _ M.el :=
    sup_le (Ideal.map_le_iff_le_comap.2 fun x m => Module.mem_annihilator.2 (h.toBase_ring_smul_el_eq_zero e x m)) h.annihilator
  refine ⟨fun a b x m => act_eq_zero (l m) a b, fun hx u => isIso_act hx (bijective_smul h.saturated ⟨_, _, hx⟩ fun y hy m => ?_)⟩
  obtain ⟨t, a, b⟩ := exists_form fun z => u y z ((generic_lines y).2 hy.2) m
  exact ⟨t, b, Module.mem_annihilator.1 (l a)⟩

end RamanujanBound.Average.Roots
