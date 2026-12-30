import Gln.GaussianModel.FormsAsCovers.NearClass.ProductWithLine.Defs
import Gln.GaussianModel.FormsAsCovers.NearClass.ProductWithLine.Perfect

noncomputable section

namespace FormsAsCovers.Near.Line
open Grand Grand.Variety GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology MulOpposite
open Grand.ParametrisedFamilies (pair)
open Toric (lin seg)
open scoped Pointwise
variable {K E E' : Type} [OpField K] [AddCommGroup E] [Module ℚ E] [AddCommGroup E'] [Module ℚ E'] {d d' : ℕ}

theorem le_excess_inl {X : Pads K E} {X' : Pads K E'} (P : Product X X') (one : excess K 1 (1 : Set X'.F) ∅ = 1) {V} (f : Set.Finite V) {Λ : ℝ} (p : 0 < Λ) :
    excess K Λ V ∅ ≤ excess K Λ (P.inl '' V) ∅ := by
  refine (le_iff_forall_one_lt_le_mul₀ excess_nonneg).2 fun c l => ?_
  have z := one_pos.trans l
  have := P.le (t := c⁻¹) f finite_one p one_pos ⟨by positivity, inv_lt_one_of_one_lt₀ l⟩
  rw [one, sub_self, zero_div, add_zero, image_one, map_one, singleton_one, tens_one, ← image_empty (ev (F := P.G)), excess_ev (f.image _) finite_empty] at this
  exact this.trans ((excess_le_mul l.le).trans_eq (by rw [mul_comm]; congr 2; field_simp))

open Product in
theorem exists_times (X : Variety K E d) (X' : Variety K E' d') (one : excess K 1 (1 : Set X'.F) ∅ = 1) :
    ∃ (Y : Variety K (E × E') (d + d')) (f : X.Hom Y.toPads (.inl E E')), (∀ {V Λ}, Set.Finite V → 0 < Λ → excess K Λ V ∅ ≤ excess K Λ (f.hom '' V) ∅) ∧
      ∀ D D', IsPolytope D → IsPolytope D' → Y.vol (pair D D') = X.vol D * X'.vol D' := by
  obtain ⟨P⟩ : Nonempty (Product X.toPads X'.toPads) := inferInstance
  have := X.finite
  have := X'.finite
  have k := P.axioms X.axioms X'.axioms
  have vol {D D'} := P.vol_pair (D := D) (D' := D') X.axioms X'.axioms
  have prod : Grand.ParametrisedFamilies.IsProduct P.pads.Γ X.H X'.H := by
    refine ⟨X.polytope, X'.polytope, P.pads.absorbs, P.pads.Γ_mono, (P.pads.Γ_le_iSup · ·), fun {D D' u} p p' e => ?_, fun p q p' q' l l' => le_iInf₂ fun t z => ?_⟩
    · refine le_trans (inf_le_inf le_rfl (P.pads.Γ_mono fun G => by simp [seg])) (k.Γ_inf (D := pair D D') (φ := u) ((p.comp _).fun_add (p'.comp _)) ?_).le
      obtain ⟨φ, ψ⟩ := u
      obtain rfl | rfl := e
      · have := congrArg (X.vol D * ·) (X'.vol_affine p' ψ)
        simp (disch := fun_prop) only [mul_add, ← vol] at this
        unfold pair at this ⊢; simpa [add_assoc] using this
      · have := congrArg (· * X'.vol D') (X.vol_affine p φ)
        simp (disch := fun_prop) only [add_mul, ← vol] at this
        unfold pair at this ⊢; simpa [add_right_comm _ (D' _)] using this
    obtain ⟨n, z, lt⟩ := (tendsto_inv_nat.eventually (Ioo_mem_nhdsGT z)).exists
    have a := X.isPolytope_narrow n
    have a' := X'.isPolytope_narrow n
    refine le_trans ?_ ((P.stairs X.axioms X'.axioms (p.add a) (p'.add a') (q.add a) (q'.add a') (by simpa) (by simpa)).trans ?_) <;> simp only [← Product.pair_add, ← smul_pair]
    · exact inf_le_inf (P.pads.Γ_le_space z fun _ => le_rfl) (P.pads.Γ_le_space z fun _ => le_rfl)
    · exact P.pads.space_mono fun G => add_le_add le_rfl (mul_le_mul_of_nonneg_right lt.le (P.pads.H_nonneg G))
  have exact : Toric.SegExact P.pads.Γ := ⟨fun _ _ l => P.pads.Γ_mono l,
    fun p φ => P.pads.le_Γ ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).mono fun t z => (prod.exact p φ z).1).frequently,
    fun φ p => le_trans (P.pads.Γ_mono fun G => by simp [seg, add_assoc]) ((k.Γ_sup p φ).ge.trans (sup_le_sup le_rfl (P.pads.Γ_mono fun G => by simp [seg])))⟩
  have f D := Rk_ne_top (k.fg_Γ D) ⊥
  have mono : Monotone P.pads.vol := fun _ _ l => ENNReal.toReal_mono (f _) (Rk.mono_left (P.pads.Γ_mono l))
  have val : Toric.IsValuation P.pads.vol := exact.isValuation (r := fun Z => (Rk Z ⊥).toReal) (fun D φ _ => by
      erw [← P.pads.map_Γ, Rk.map_bot, LinearMap.ker_eq_bot.2 (P.pads.unit.val_isUnit φ).smul_bijective.1]) fun _ _ _ _ => by
    rw [← ENNReal.toReal_add (Rk_ne_top ((k.fg_Γ _).sup (k.fg_Γ _)) _) (ne_top_of_le_ne_top (f _) (Rk.mono_left inf_le_left)), Rk.sup_add_inf bot_le,
      ENNReal.toReal_add (f _) (f _)]
  obtain ⟨Y, e⟩ := val.exists_numbers (d := d + d') (fun _ _ _ _ l => mono l) fun D p => by
    obtain ⟨n, l⟩ := P.pads.exists_le p
    refine ⟨X.vol ((n : ℝ) • X.H) * X'.vol ((n : ℝ) • X'.H), fun t z => ENNReal.abs_toReal.trans_le ((mono (smul_le_smul_of_nonneg_left l (by positivity))).trans ?_)⟩
    have a := X.polytope.natCast_smul n
    have a' := X'.polytope.natCast_smul n
    rw [smul_pair, smul_pair, vol (a.ratCast_smul z.le) (a'.ratCast_smul z.le), X.vol_smul a z.le, X'.vol_smul a' z.le, pow_add]; linarith
  have back {J s D} (m : move J s ∈ P.pads.𝒜 D) : s ∈ P.pads.𝒜 D := let ⟨g, e⟩ := exists_move_eq J s; by simpa [e] using k.copy_mem g⁻¹ m
  refine ⟨⟨P.pads, k, Y, fun p => (e _ p).symm⟩, ⟨P.inl, P.inl_emb, by simp [← map_ev], fun {D s} m => ?_⟩, fun f => le_excess_inl P one f, fun _ _ => vol⟩
  obtain ⟨s, rfl⟩ := UltraPower.mk_surjective late s
  refine back (J := GaussianFoundations.TestsBoundedBy.even) (P.pads.𝒜_mono (a := pair D 0) (fun _ => (add_zero _).le) ?_)
  simpa [move_mk] using! P.mem_pair X.axioms X'.axioms m (s' := 1) (D' := 0) (by simpa using X'.const_mem 1)

theorem nonempty_cylinder [Algebra ℚ K] (X : Variety K E d) : Nonempty (Cylinder X) := by
  obtain ⟨X', one, v⟩ := exists_line K
  obtain ⟨Y, f, l, e⟩ := exists_times X X' one
  exact ⟨Y, f, l, fun {D a b} p l => (e D (lin a ⊔ lin b) p (by fun_prop)).trans (by rw [v a b l, mul_comm])⟩

def cylinder [Algebra ℚ K] (X : Variety K E d) : Cylinder X := (nonempty_cylinder X).some

end FormsAsCovers.Near.Line
