import Gln.GaussianModel.RationalPoints.Construction.GradedFibre.Lifting

noncomputable section
namespace GaussianFoundations.Points.Construction.Recording
open Finset Lin.Sub GaussianFoundations.Flag Maass
variable {L : Lin} [World L] {Λ : Type} [Fintype Λ] [DecidableEq Λ] {η η' C : ℝ} {n R : ℕ} {h : HardFlag L C n}

theorem Fibre.Recorded.mono {ι : Type} [Finite ι] {D : Fibre h ι Λ} (r : D.Recorded η) (l : η ≤ η') : D.Recorded η' :=
  fun G f a b => (r G f a b).trans (by gcongr)

def record (p : Equiv.Perm (Fin R) × (Λ × Fin R → ZMod 2)) : Record Λ R := .of p.1 {v | p.2 v = 1}

variable (D : Fibre h Unit Λ) (B : Bits (Λ × Fin h.R) h.partition) (one : ∀ π v, B.bit π v 1 = D.link v.1 v.2 (π v.2))
  (o : ∀ π v, (B.bit π v).In (On D.Sᶜ))

theorem joint_record (ρ) : B.joint.map record ρ = ρ.fits.sup fun π => B.cell π (if · ∈ ρ.left then 1 else 0) ⊓ D.H π := by
  simp only [Partition.map_apply, D.H_eq, pow_unit]
  refine le_antisymm (Finset.sup_le fun p m => ?_) (Finset.sup_le fun π m =>
    le_sup_of_le (b := (π, (if · ∈ ρ.left then 1 else 0))) (mem_filter.2 ⟨mem_univ _, by simpa [record] using Record.mem_fits_iff_of.1 m⟩) le_rfl)
  obtain rfl := (mem_filter.1 m).2
  refine le_sup_of_le (Record.fits_of ..) (inf_le_inf_right _ (congrArg _ (funext fun v => ?_)).le)
  obtain e | e := bit_cases (p.2 v) <;> simp [record, e]

def Fibre.splitting : D.Splitting where
  E := B.joint.map record
  free ρ := joint_record D B ρ ▸ D.free_sup _ fun π _ => (On _).finsetInf fun v _ => o π v _
  le ρ := joint_record D B ρ ▸ sup_mono_fun fun π _ => inf_le_inf_right _ (Finset.le_inf fun v m => inf_le_of_le (mem_univ v) (by simp [m, one]))
  disjoint ρ := by
    have k (π) (s : Finset _) : s.sup (B.bit π · 1) ⊓ s.inf (B.bit π · 0) ≤ ⊥ := by
      induction s using Finset.induction with
      | empty => simp
      | insert v s n e =>
        have i (c) : Indep (B.bit π v c) (s.sup (B.bit π · 1)) := .symm <| .finsetSup fun w m => B.indep π (ne_of_mem_of_not_mem m n) ..
        have := inf_sup_pow (i 1) (i 0)
        rw [((B.bit π v).disjoint one_ne_zero).eq_bot, pow_unit, bot_sup_eq] at this
        rw [sup_insert, inf_insert]
        exact le_trans (le_inf ((inf_le_inf_left _ (inf_le_left.trans le_sup_left)).trans this.ge) (inf_le_right.trans inf_le_right)) e
    rw [joint_record D, Layout.lower, D.sup_eq_mix, D.sup_eq_mix, ← Partition.mix_inf]
    refine bot_unique ((Partition.mix_mono _ fun π => ?_).trans h.partition.mix_bot.le)
    split
    · exact le_trans (inf_le_inf (sup_mono_fun fun v _ => inf_le_of_le (mem_insert_self ..) (one ..).ge)
        (Finset.le_inf fun v m => inf_le_of_le (mem_univ v) (by simp [mem_compl.1 m]))) (k π ρ.leftᶜ)
    · simp

include one o in
theorem Fibre.recorded_of_moves [Halves L] (pos : 0 ≤ η') (l : ∀ a b, (Recording.signs Unit h.partition).moves (bits a b) h.F ≤ η)
    (left : ∀ ℓ a, (Recording.signs Unit B.joint).moves (dots (fun p i => p.2 (ℓ, i)) a) h.F ≤ η') :
    D.Recorded (2 * (√(Fintype.card (Bool × Λ)) * (η' + 2 * η + 6 * (√(Fintype.card Λ) * η')))) := by
  have : 0 ≤ η := by simpa using l 0 0
  obtain ⟨G, f, d⟩ := exists_fixed B.joint Prod.snd pos left
  obtain ⟨G', f', d'⟩ := exists_fixed B.joint (fun p (v : (Bool × Λ) × Fin h.R) => p.2 (v.1.2, bif v.1.1 then p.1.symm v.2 else v.2)) (F := h.F)
    (η := η' + 2 * η + 6 * (√(Fintype.card Λ) * η')) (by positivity) <| by
      rintro ⟨_ | _, ℓ⟩ b
      · exact (left ℓ b).trans (by linarith [d2_nonneg G h.F])
      have := moves_twist B.joint (g := fun p i => p.2 (ℓ, i)) (η := η + 2 * d2 G h.F) (fun u _ => f u _) (.mk' (fun a p => bits a b p.1) (by simp [funext_iff]))
        fun a => (Action.moves_le _ _ G h.F).trans (add_le_add ((B.moves_fst (bits a b) _).trans_le (l a b)) le_rfl)
      rw [show dots _ b = fun p : _ × (Λ × Fin h.R → ZMod 2) => bits (fun i => p.2 (ℓ, i)) b p.1 from
        funext fun p => (Fintype.sum_equiv p.1 _ _ (by simp [mul_comm])).symm]
      exact (Action.moves_le _ _ h.F G).trans ((add_le_add this le_rfl).trans (by linarith [d2_comm G h.F]))
  refine (D.splitting B one o).recorded (fun u => mix_of_signs B.joint (f' u) _ fun p q e => ?_) d'
  have a (v : _ × _) : p.2 v = q.2 v := congrFun e ((false, v.1), v.2)
  have b (ℓ j) : p.2 (ℓ, p.1.symm j) = q.2 (ℓ, q.1.symm j) := congrFun e ((true, ℓ), j)
  ext; exacts [by simp [record, a], by simp [record, b]]

end GaussianFoundations.Points.Construction.Recording
