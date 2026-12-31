import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Forms.SignProjector
import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Forms.StrongForm
namespace SteinbergForms.Definite.Wang
open Crossing Filter Forms Signs
variable [Datum] {a : GaussianFoundations.Ideles.Place F → ℂ} {φ : auto}

theorem Signs.exists_wang (u : Unsigned φ.1) :
    ∃ k ∈ quiet, shift k φ = φ ∧ (∀ φ : auto, Fixed φ.1 → shift k (shift k φ) = φ) ∧ ∀ φ, shift k φ = φ → Unsigned φ.1 := by
  obtain ⟨two, eight⟩ | no := em (ℓ = 2 ∧ 8 ∣ n)
  swap; · exact ⟨1, one_mem _, by simp, by simp, fun _ _ a b => (no ⟨a, b⟩).elim⟩
  obtain ⟨k, fix, s, norm⟩ := u two eight
  have q := mem_trivialPart_iff.2 s
  refine ⟨k, q, Subtype.ext (funext fix), fun φ f => (shift_mul ..).symm.trans (Subtype.ext (funext (f.of_pow (mem_trivialPart_iff.1 (mul_mem q q)) fun v l => ⟨2, ?_⟩))),
    fun φ e _ _ => ⟨k, fun g => congr(($e).1 g), s, norm⟩⟩
  rw [Units.val_mul, map_mul, map_mul, norm v l, ← pow_add]; exact congrArg _ (by omega)

theorem Signs.exists_isSignSelectingTest (f : IsForm a φ.1) (ne : φ.1 1 ≠ 0) (ramanujan : ∀ᶠ v in cofinite, ‖a v‖ ≤ n) :
    ∃ U V e, IsSignSelectingTest U V e ∧ Nest U.group V ∧ V ≤ flat ⊓ powers ∧ ∃ ψ ∈ translates φ ⊓ fixedBy V, op e ψ ≠ 0 := by
  obtain ⟨M, nz, level⟩ := f.level
  obtain ⟨U, e, t, mild, carries, ne⟩ := exists_start f ne nz level
  obtain ⟨V₀, nest, small⟩ := exists_nest U ((deeply_keeps t).and (deeply_powers.and (deeply_steady nz)))
  obtain ⟨N, pos, le⟩ := level_of nest.level
  have sub : Adelic.level D ∅ N ≤ U.group := fun _ m => nest.le (le m)
  obtain ⟨S, spare, ell, stage⟩ := exists_stage U nest pos le ramanujan
  obtain ⟨k, q, fix, square, sign⟩ := exists_wang f.unsigned
  obtain ⟨ι, _, c, g, mem, hecke⟩ := exists_hecke t (fun g z => sup_le_sup_left (Subgroup.comap_mono (level_le (one_dvd M))) _
    (by simpa using! (Tests.mem_core.1 (Tests.mem_cylinder.1 (carries.support z)) 1 (one_mem _)).1)) pos sub (mem_trivialPart_iff.1 q) S
  obtain ⟨T, out, mem⟩ := exists_above mem
  obtain ⟨W, V, A⟩ := stage T out
  obtain ⟨x, y⟩ := le_inf_iff.1 (above_le (U := U) (fun v m l => out v m (ell l)) (out _ · spare))
  have within := A.within.1.trans (sup_le x mild)
  obtain ⟨_, G⟩ := A.exists_gives (k := k) (c := c) within t (fun i => ⟨mem i, x (mem i)⟩) fun ψ m => by
    obtain ⟨ψ, l, eq⟩ := exists_op t pos sub (A.op_level t sub (fun h m => (small h (le m)).1) m)
    rw [← eq]; ext g
    simpa [val_op t.isFinite.integrable] using hecke ψ l g
  obtain ⟨e', s, sees⟩ := A.exists_isSignSelectingTest within t q square sign G
  obtain ⟨ψ, m, χ, m', seen⟩ := A.exists_seen within t f nest.le (fun h m => by
    obtain ⟨-, z, k, l, rfl⟩ := (small h m).2.2
    rw [shift_mul, shift_central]; exact Subtype.ext (funext (level · k l)))
    (fun z => ne (val_op t.isFinite.integrable φ ▸ congr(($z).1 1))) fun _ => op_swap t carries f.fixed level
  exact ⟨A.wide within, V, e', s, A.1, le_inf (fun _ m => (within (A.le m)).1.2) (A.within.2.trans (sup_le y fun h m => (small h m).2.1)), ψ, m, mt (sees χ m' ψ m.2
    ((Submodule.span_le (p := (shift k).eqLocus 1)).2 (Set.range_subset_iff.2 fun h => (shift_comm f.fixed q h).trans (congrArg (shift h) fix)) m.1)) seen⟩

theorem exists_family {f : Statement.Eigenform n F D} (_ : Statement.Admissible n F D) (st : f.IsSteinberg) (ramanujan : f.Ramanujan) :
    ∃ (U : _) (e : _) (Q : Turns U), IsTest U e ∧ ∫ u, e u = 0 ∧ Q.Commutes e ∧ Nonempty (Q.Family e (∑ i, f.α · i)) := by
  obtain ⟨φ, form, ne⟩ := Crossing.exists_form _ st
  replace ramanujan : ∀ᶠ v in cofinite, ‖∑ i, f.α v i‖ ≤ n := Eventually.mono ramanujan fun _ h => (norm_sum_le ..).trans (by simp [h])
  obtain ⟨U, V, e, s, N, le, ψ, mem, ne⟩ := exists_isSignSelectingTest (φ := ⟨φ, isAuto form⟩) form ne ramanujan
  obtain ⟨g, ne⟩ := Function.ne_iff.1 (Subtype.coe_ne_coe.2 ne)
  obtain ⟨h, m, eq⟩ := U.onto (CM.det g)
  obtain ⟨δ, x, rfl⟩ := exists_of_det eq
  rw [(op e ψ).2.2, val_op s.1.isFinite.integrable, s.1.act_mul m] at ne
  exact ⟨U, s.exists_family (φ := shift h ψ) N le ((isForm_of_mem (φ := ⟨φ, isAuto form⟩) form mem.1).mul_right h) (N.shift_mem m mem.2) ne ramanujan⟩

end SteinbergForms.Definite.Wang
