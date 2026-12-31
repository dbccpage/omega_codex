import Gln.GaussianModel.SteinbergForms.Variety.FunctionField.ConstantApproximation
import Gln.GaussianModel.SteinbergForms.Variety.Extension.GenericPoints

noncomputable section
namespace SteinbergForms.Twigs
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Variety

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι : Type} [MulAction G P] {S : Variety Ω G P}

variable (S ι) in
structure Vars extends S.Ground where
  var : ι → S.Var
  field : SubField Ω
  le (i : ι) : toGround.GroundFieldLe (var i).toGround
  const_le : const ≤ field
  le_old : field ≤ old const
  field_K (i : ι) {T : Frame Ω G P} : T ∈ frames → ∀ ψ, field (T.K (var i).pt ψ)
  field_le (i : ι) : field ≤ (var i).field
  rational {i j : ι} : j ≠ i → ∀ {T}, T ∈ frames → ∀ ψ, (var i).const (T.K (var j).pt ψ)

theorem Vars.rich_field (v : Vars ι S) : v.field.Rich := v.rich.hasPackingsAndSwaps_of_le_of_le v.const_le v.le_old

def Vars.single (v : S.Var) : Vars Unit S :=
  ⟨v.toGround, fun _ => v, v.field, fun _ => .refl _, v.const_le, v.field_le_overfield_const, fun _ _ => v.field_K, fun _ => le_rfl, fun n => (n rfl).elim⟩

theorem exists_vars [Finite ι] {F : S.Ground} {z} (h : F.Independent z) : ∃ v : Vars ι S, v.toGround = F := by
  let N (s : Finset ℕ) := F.const ⊔ s.sup fun n => F.adjoin (z n)
  have grow (s n) (r : (N s).Rich) : (F.enlarge (N s) le_sup_left r).adjoin (z n) = N (insert n s) := by
    rw [(F.le_enlarge ..).adjoin_eq]; simp [N, sup_assoc, sup_comm (F.adjoin _)]
  have gen (s n) (r : (N s).Rich) (l : ∀ m ∈ s, m < n) : (F.enlarge (N s) le_sup_left r).Generic (z n) :=
    have ⟨F', k, g, q⟩ := h n
    g.anti ⟨sup_le k.const (Finset.sup_le fun m x => (k.adjoin_le _).trans (q m (l m x)).adjoin_eq.le), k.frames⟩
  have o (s) : N s ≤ old F.const := by
    induction s using Finset.induction_on_max with
    | empty => simpa [N] using F.rich.swaps_iff_le_exchangeable.1 F.rich.swaps
    | insert n s l k =>
      have r := F.rich.hasPackingsAndSwaps_of_le_of_le (F := N s) le_sup_left k
      exact grow s n r ▸ (Var.field_le_overfield_const ⟨_, _, gen s n r l⟩).trans (auxiliary_comparison k)
  have r (s) : (N s).Rich := F.rich.hasPackingsAndSwaps_of_le_of_le le_sup_left (o s)
  have sym (s : Finset ℕ) : ∀ i ∈ s, (F.enlarge (N (s.erase i)) le_sup_left (r _)).Generic (z i) := by
    induction s using Finset.induction_on_max with
    | empty => simp
    | insert n s l k =>
      refine Finset.forall_mem_insert .. |>.2 ⟨gen _ _ _ (by grind), fun i m => ?_⟩
      obtain ⟨_, g⟩ := Var.generic_symm ⟨_, _, k i m⟩ (y := z n) 
        ((gen s n (r _) l).anti ⟨((grow ..).trans (congrArg N (Finset.insert_erase m))).le, le_rfl⟩)
      rw [Finset.erase_insert_of_ne (l i m).ne']
      exact g.anti ⟨(grow ..).ge, le_rfl⟩
  obtain ⟨e, inj⟩ := Countable.exists_injective_nat ι
  let s := (Set.finite_range e).toFinset
  have m (i) : e i ∈ s := by simp [s]
  have mem {s : Finset ℕ} {n T} (k : n ∈ s) (t : T ∈ F.frames) (ψ) : N s (T.K (z n) ψ) :=
    SubField.sup_right (Finset.le_sup (f := fun n => F.adjoin (z n)) k (F.adjoin_K t _ _))
  exact ⟨⟨F, fun i => ⟨_, _, sym s _ (m i)⟩, N s, fun _ => ⟨le_sup_left, le_rfl⟩, le_sup_left, o s, fun i _ => mem (m i),
    fun i => by simp only [Var.field, grow, Finset.insert_erase (m i), le_rfl], fun n _ => mem (Finset.mem_erase.2 ⟨inj.ne n, m _⟩)⟩, rfl⟩

end SteinbergForms.Twigs
