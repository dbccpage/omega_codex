import Gln.GaussianModel.FormsAsCovers.Sheaf.Growth.InductionStep
import Gln.GaussianModel.FormsAsCovers.Sheaf.SequenceRing.Main
import Gln.GaussianModel.FormsAsCovers.Sheaf.SequenceRing.LimitModule

namespace FormsAsCovers.Sheaf.Growth

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology FormsAsCovers.Sheaf.Ring
open Grand.Toric (seg seg_nsmul)

variable {K E I : Type} [OpField K] [AddCommGroup E] {d r s : ℕ} {h Q : Val E → ℝ} {φ ψ : E} {t : ℝ}

def Edges (r : ℕ) (h : Val E → ℝ) : Prop := ∃ φ : Fin r → E, (∀ j, seg (φ j) ≤ h) ∧ 0 ≤ h ∧ h ≤ ∑ j, seg (φ j)

theorem edges_seg (φ : E) : Edges 1 (seg φ) := ⟨fun _ => φ, by simp [Toric.seg_nonneg]⟩

theorem Edges.add : Edges r h → Edges s Q → Edges (r + s) (h + Q)
  | ⟨φ, a, b, c⟩, ⟨ψ, a', b', c'⟩ => ⟨Fin.append φ ψ, Fin.addCases (fun j => by simpa using le_add_of_le_of_nonneg (a j) b')
    fun j => by simpa using le_add_of_nonneg_of_le b (a' j), add_nonneg b b', by simpa [Fin.sum_univ_add] using add_le_add c c'⟩

theorem exists_edges (p : IsPolytope h) (z : 0 ≤ h) : ∃ r, Edges r h := by
  obtain ⟨s, le, vertex⟩ := isPolytope_iff.1 p
  refine ⟨_, (s.equivFin.symm ·), fun j G => max_le (le _ (Subtype.prop _) G) (z G), z, fun G => ?_⟩
  obtain ⟨φ, m, e⟩ := vertex G
  exact le_trans (by simp [seg, ← e]) (Finset.single_le_sum (f := fun j => seg (s.equivFin.symm j).1) (fun _ _ => Toric.seg_nonneg _) (Finset.mem_univ (s.equivFin ⟨φ, m⟩)) G)

theorem Edges.nsmul (n : ℕ) : Edges r h → Edges r (n • h)
  | ⟨φ, a, b, c⟩ => ⟨(n • φ ·), fun j => by grw [seg_nsmul, a], nsmul_nonneg b n, by simp only [seg_nsmul, ← Finset.smul_sum]; gcongr⟩

variable [Module ℚ E] (X : Variety K E d)

theorem exists_zonotope (r : ℕ) : ∃ e, ∀ φ : Fin r → E, Grows X.toPads (X.H + ∑ j, seg (φ j)) e := by
  induction r with
  | zero => simpa using exists_grows X.axioms X.polytope one_pos (one_smul ..).le
  | succ r ih =>
    obtain ⟨e, ih⟩ := ih
    refine (exists_step d e).imp fun _ step φ => ?_
    rw [Fin.sum_univ_castSucc, ← add_assoc]
    exact step _ (X.polytope.add (by fun_prop)) ⟨1, one_pos, by simpa using Finset.sum_nonneg fun _ _ => Toric.seg_nonneg _⟩ (ih _)

theorem exists_uniform (r : ℕ) (pos : 0 < t) : ∃ e, ∀ h, Edges r h → t • X.H ≤ h → Grows X.toPads h e := by
  obtain ⟨e, grows⟩ := exists_zonotope X r
  obtain ⟨c, big⟩ := exists_nat_gt (t⁻¹ + r)
  have c0 : (0 : ℝ) < c := big.trans_le' (by positivity)
  refine ⟨_, fun h ⟨φ, a, z, b⟩ low => (grows φ).compare X.axioms (c := c) (mod_cast c0) ((le_add_of_nonneg_of_le X.H_nonneg b).trans
    (le_self_nsmul (add_nonneg X.H_nonneg (z.trans b)) (mod_cast c0.ne'))) fun δ p => ⟨1, X.𝒜_mono (a := 0) ?_ (by simpa using X.const_mem 1), isUnit_one⟩⟩
  have : X.H + ∑ j, seg (φ j) ≤ (c : ℝ) • h := by
    grw [← big.le, add_smul, (le_inv_smul_iff_of_pos pos).2 low, Finset.sum_le_card_nsmul _ _ _ fun j _ => a j, Nat.cast_smul_eq_nsmul, Finset.card_fin]
  grw [this, smul_smul, div_mul_cancel₀ _ c0.ne', sub_self]

theorem hasGraphs {G : Type} [AddCommGroup G] [Module ℚ G] [DecidableEq G] [Algebra ℚ K] [hard : RamanujanBound.IsHard (lin K)] {𝒰 : Ultrafilter I} {deg : I → G →+ Val E → ℝ} {H f : G} {φ a₁ a₂ a₃ a₄ a₅}
    (pos : 0 < t) (h : ∀ᶠ i in 𝒰, Edges r (deg i H) ∧ t • X.H ≤ deg i H) :
    letI T := Tower.mk 𝒰 K (fun _ => E) d (fun _ => X) deg H f φ a₁ a₂ a₃ a₄ a₅; HasGraphs T.ρ T.Pos atTop T.h T.pencil := by
  let T := Tower.mk 𝒰 K (fun _ => E) d (fun _ => X) deg H f φ a₁ a₂ a₃ a₄ a₅
  refine Tower.Grows.hasGraphs (T := T) ((exists_uniform X (r + 1) pos).imp fun e grows => .of_forall fun J => h.mono fun i h => ?_) hard.out.choose_spec
  rw [map_add, T.deg_smul, Rat.cast_inv, Rat.cast_natCast, ← T.seg_eq]
  exact grows _ (h.1.add (edges_seg _)) (le_add_of_le_of_nonneg h.2 (Toric.seg_nonneg _))

theorem vol_nsmul_seg (p : IsPolytope h) (φ : E) (n : ℕ) : X.vol (h + n • seg φ) = X.vol h + n * (X.vol (h + seg φ) - X.vol h) := by
  have shift (D) (φ : E) : X.vol (fun G => D G + G φ) = X.vol D := by rw [Pads.vol, ← X.map_Γ, gauge_map_eq _ (injective_act X (X.unit.val_isUnit φ))]; rfl
  induction n using Nat.twoStepInduction with
  | zero | one => simp
  | more n a b =>
    have := X.vol_affine (p.add ((Toric.isPolytope_seg φ).natCast_smul n)) φ
    rw [← shift (fun G => _ + max (-G φ) 0) φ, ← shift (fun G => _ + |G φ|) φ] at this
    have : X.vol (h + (n + 1) • seg φ) + X.vol (h + (n + 1) • seg φ) = X.vol (h + (n + 2) • seg φ) + X.vol (h + n • seg φ) := by
      convert this using 3 <;> simp [seg, add_mul, funext_iff] <;> grind
    push_cast at b ⊢; linarith

theorem vol_nsmul_seg_le (p : IsPolytope h) (φ : E) {n : ℕ} (z : 0 < n) : X.vol (h + n • seg φ) ≤ n * X.vol (h + seg φ) := by
  nlinarith [vol_nsmul_seg X p φ n, vol_nonneg X h, (Nat.one_le_cast (α := ℝ)).2 z]

def Legs (φ ψ : E) : Prop := ∃ c > 0, ∀ᶠ N : ℕ in atTop, c * N ^ 2 ≤ X.vol (X.H + N • (seg φ + seg ψ))

variable {X}

theorem Legs.le_vol : Legs X φ ψ → ∃ c > 0, ∀ {S N : ℕ}, 0 < S → 0 < N → c * (S * N) ≤ X.vol (X.H + seg (S • ψ) + seg (N • φ)) := by
  refine Exists.imp fun c => And.imp_right fun l S N s n => ?_
  obtain ⟨k, z, l⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.atTop_mul_const' (mul_pos s n)).eventually l)).exists
  have p φ := X.polytope.add (Toric.isPolytope_seg φ)
  grw [id, show X.H + (k * (S * N)) • (seg φ + seg ψ) = X.H + seg ((k * S) • N • φ) + (k * N) • seg (S • ψ) by simp only [seg_nsmul]; module,
    vol_nsmul_seg_le X (p _) _ (mul_pos z n), add_right_comm, seg_nsmul (k * S), vol_nsmul_seg_le X (p _) _ (mul_pos z s)] at l
  exact le_of_mul_le_mul_left (a := (k ^ 2 * S * N : ℝ)) (by push_cast at l; linarith) (by positivity)

variable (l : Legs X φ ψ) {𝒰 : Ultrafilter I} {c N : I → ℕ+} (S : I → ℕ+) (fast : Tendsto (fun i => (c i ^ d / N i : ℝ)) 𝒰 (𝓝 0))

include l fast in
theorem Legs.huge : Tendsto (fun i => X.vol ((c i : ℕ) • X.H + seg ((S i : ℕ) • ψ)) / X.vol ((c i : ℕ) • X.H + seg ((S i : ℕ) • ψ) + seg ((N i : ℕ) • φ))) 𝒰 (𝓝 0) := by
  obtain ⟨a, z, low⟩ := l.le_vol
  refine squeeze_zero (fun _ => div_nonneg (vol_nonneg ..) (vol_nonneg ..)) (fun i => ?_) (zero_mul (X.vol (X.H + seg ψ) / a) ▸ fast.mul_const _)
  have up : X.vol ((c i : ℕ) • X.H + seg ((S i : ℕ) • ψ)) ≤ S i * (c i ^ d * X.vol (X.H + seg ψ)) := by
    have p := X.polytope
    rw [← vol_nat_smul X (by fun_prop), Nat.cast_smul_eq_nsmul, smul_add, seg_nsmul]
    exact (vol_nsmul_seg_le X (by fun_prop) _ (S i).pos).trans (by gcongr; exact le_self_nsmul (Toric.seg_nonneg _) (c i).ne_zero)
  exact (div_le_div₀ ((vol_nonneg ..).trans up) up (by positivity) ((low (S i).pos (N i).pos).trans (by gcongr; exact le_self_nsmul X.H_nonneg (c i).ne_zero))).trans_eq
    (by field_simp)

variable [Algebra ℚ K]

abbrev Legs.tower : Tower I (ℚ × ℚ) := .of X 𝒰 _ _ (fun _ => by have := X.polytope; fun_prop)
  (fun i => ⟨1, one_pos, (one_smul ..).trans_le (le_add_of_le_of_nonneg (le_self_nsmul X.H_nonneg (c i).ne_zero) (Toric.seg_nonneg _))⟩) (l.huge S fast)

theorem Legs.hasGraphs [RamanujanBound.IsHard (lin K)] : letI T := l.tower S fast; HasGraphs T.ρ T.Pos atTop T.h T.pencil :=
  have ⟨r, e⟩ := exists_edges X.polytope X.H_nonneg
  Growth.hasGraphs X (r := r + 1) one_pos <| .of_forall fun i => by
    simpa using And.intro ((e.nsmul (c i)).add (edges_seg ((S i : ℕ) • ψ))) (le_add_of_le_of_nonneg (le_self_nsmul (a := X.H) X.H_nonneg (c i).ne_zero) (Toric.seg_nonneg ((S i : ℕ) • ψ)))

end FormsAsCovers.Sheaf.Growth
