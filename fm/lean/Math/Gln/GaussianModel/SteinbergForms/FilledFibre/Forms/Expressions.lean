import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.JetLengthMeans

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Divisor (Ample)
open Maass.Reduction.ValuationRanks.Valuations (diag)

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {Y : Frames n K} {E : Divisor n}

namespace FilledFibreForms
variable {M N : ∀ ρ : Rep Y, K.Mod ρ.m} {v : Y.Vertex}

def IsSolved (M : ∀ ρ : Rep Y, K.Mod ρ.m) : Prop := ∃ (ι : Type) (_ : Fintype ι) (h f : List (ι → Y.ringOff Y.sites)) (g : ι → Y.ringOff Y.sites),
  ∀ ρ x, x ∈ M ρ ↔ ∃ w : ι → _, (∀ j, w j ∈ sub ρ.V) ∧ (∀ r ∈ h, ∑ j, sub.onMap (ρ.op (r j)) (w j) = 0) ∧
    (∀ r ∈ f, ∑ j, sub.onMap (ρ.op (r j)) (w j) ∈ (ball 0 : K.Mod ρ.m)) ∧ ∑ j, sub.onMap (ρ.op (g j)) (w j) = x

namespace IsSolved
theorem top : IsSolved fun ρ : Rep Y => sub ρ.V := ⟨Unit, inferInstance, [], [], 1, fun _ _ => by simp [(Equiv.funUnique Unit _).symm.surjective.exists]⟩
protected theorem lat : IsSolved fun ρ : Rep Y => lat ρ.V :=
  ⟨Unit, inferInstance, [], [1], 1, fun _ _ => by simp [(Equiv.funUnique Unit _).symm.surjective.exists, lat]⟩

theorem le (h : IsSolved M) (ρ) : M ρ ≤ sub ρ.V := fun x m => by
  obtain ⟨ι, _, _, _, g, h⟩ := h
  obtain ⟨w, k, -, -, rfl⟩ := (h ρ x).1 m
  exact sum_mem fun j _ => (act_sub ..).trans_le (sub_le_sub_iff_le.2 (ρ.stable (g j))) ((mem_act _).2 ⟨_, k j, rfl⟩)

theorem combine {P : ∀ ρ : Rep Y, K.Mod ρ.m} (a b c d) (p : IsSolved M) (q : IsSolved N) (e : ∀ ρ z, z ∈ P ρ ↔ ∃ x ∈ M ρ, ∃ y ∈ N ρ,
    sub.onMap (ρ.op c) x = sub.onMap (ρ.op d) y ∧ sub.onMap (ρ.op a) x + sub.onMap (ρ.op b) y = z) : IsSolved P := by
  obtain ⟨ι, _, h, f, g, p⟩ := p
  obtain ⟨κ, _, h', f', g', q⟩ := q
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim (c * g ·) (fun j => -(d * g' j)) :: (h.map (Sum.elim · fun _ : κ => (0 : Y.ringOff Y.sites)) ++ h'.map (Sum.elim fun _ : ι => (0 : Y.ringOff Y.sites))),
    f.map (Sum.elim · fun _ : κ => (0 : Y.ringOff Y.sites)) ++ f'.map (Sum.elim fun _ : ι => (0 : Y.ringOff Y.sites)), Sum.elim (a * g ·) (b * g' ·), fun ρ z => ?_⟩
  simp only [e, p, q, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map]
  constructor
  · rintro ⟨_, ⟨x, a, b, c, rfl⟩, _, ⟨y, a', b', c', rfl⟩, e, rfl⟩
    exact ⟨Sum.elim x y, Sum.rec a a', ⟨by simpa [add_neg_eq_zero] using e, by simpa using b, by simpa using b'⟩, ⟨by simpa using c, by simpa using c'⟩, by simp⟩
  · rintro ⟨w, a, ⟨e, b, b'⟩, ⟨c, c'⟩, rfl⟩
    exact ⟨_, ⟨fun j => w (.inl j), fun _ => a _, by simpa using b, by simpa using c, rfl⟩, _,
      ⟨fun j => w (.inr j), fun _ => a _, by simpa using b', by simpa using c', rfl⟩, by simpa [add_neg_eq_zero] using e, by simp⟩

theorem act (h : IsSolved M) (a) : IsSolved fun ρ => (ρ.op a).act (M ρ) := combine a 0 0 1 h top (by simp [mem_act])

theorem exists_eq (h : IsSolved M) : ∃ (ι : Type) (_ : Fintype ι) (H F : ∀ ρ : Rep Y, K.Mod (ι × ρ.m)) (g : _), IsCut H ∧ IsCut F ∧
    ∀ ρ, M ρ = (ρ.row g).act (sub (core (H ρ)) ⊓ F ρ) := by
  obtain ⟨ι, _, h, f, g, e⟩ := h
  refine ⟨ι, _, _, _, g, isCut h 0, isCut f 0, fun ρ => Lin.Sub.ext fun x => ?_⟩
  have : sub (core (ρ.cut h (ball 0))) = ρ.cut h (sub ⊥) := by
    rw [Rep.cut, Rep.cut, Hom.map_inf, core_sub, core_preact, Hom.map_inf, ← preact_sub]; simp
  simp only [this, e, mem_act, Lin.Sub.mem_inf, Rep.mem_cut, Rep.row_apply, Lax.map_bot, Lin.Sub.mem_bot]
  exact ⟨fun ⟨w, a, b, c, d⟩ => ⟨w.uncurry, ⟨⟨a, b⟩, a, c⟩, d⟩, fun ⟨w, ⟨⟨a, b⟩, _, c⟩, d⟩ => ⟨w.curry, a, b, c, d⟩⟩

private theorem cut_one {ι : Type} [Fintype ι] (ρ : Rep Y) (g : ι → _) (Z) : ρ.cut [g] Z = sub (ρ.V.right ι) ⊓ (ρ.row g).submodulePreimage Z := by
  ext; simp [Rep.mem_cut, mem_preact]

theorem exact_len (h : IsSolved M) (s t) : Exact v E fun ρ => len (M ρ ⊓ ball s) (ball t) := by
  obtain ⟨ι, _, H, F, g, h, f, e⟩ := h.exists_eq
  refine (h.len_core (f.inf (isCut [g] s)) (isCut [g] t) (θ := |t - s| + 1) (by positivity) fun ρ => ?_).congr fun ρ => ?_
  · grw [inf_le_right (a := F ρ), cut_one, cut_one, Hom.map_inf, twist_sub, ← preact_twist, twist_ball]
    gcongr; linarith [le_abs_self (t - s)]
  · have l := span_le_iff.1 (f.span_eq ρ).le
    rw [e, ← act_inf_preact, len_act_eq _ _ _ (by rw [act_inf_preact]; within), cut_one, cut_one, ← inf_assoc (F ρ), inf_eq_left.2 l,
      inf_comm (sub (ρ.V.right ι)), len_inf_of_le (by order), inf_assoc]

theorem exact_rk (h : IsSolved M) : Exact v E fun ρ => rk (span (M ρ)) := by
  obtain ⟨ι, _, H, F, g, h, f, e⟩ := h.exists_eq
  refine (h.rk_core.sub (h.inf (isCut [g] 0)).rk_core).congr fun ρ => ?_
  have l := (core_le_span _).trans (h.span_eq ρ).le
  rw [← (ρ.row g).rk_exact (core (H ρ))]; simp [e, cut_one, f.span_eq, ← inf_assoc, inf_eq_left.2 l]
end IsSolved
end FilledFibreForms

namespace Frames.List
open FilledFibreForms

inductive Reads (v : Y.List) (E : Divisor n) : (Y.Pt → K.Mod Unit) → K.Mod (Fin (Y.dim E)) → Prop
  | top : Reads v E (fun _ => ⊤) (sub (v.jets E))
  | bot : Reads v E (fun _ => ⊥) ⊥
  | protected ball (t : ℝ) : Reads v E (fun _ => ball t) (twist t (lat (v.jets E)))
  | sup {A B M N} : Reads v E A M → Reads v E B N → Reads v E (fun y => A y ⊔ B y) (M ⊔ N)
  | inf {A B M N} : Reads v E A M → Reads v E B N → Reads v E (fun y => A y ⊓ B y) (M ⊓ N)
  | act {A M} {D : Divisor n} {a : Y.Pt → Bop K} : Reads v E A M → a ∈ Y.forms D → Off Y.sites a →
    Reads v E (fun y => (Bop.val (a y)).act (A y)) ((v.onJets E a).act M)
  | preact {A M} {D : Divisor n} {a : Y.Pt → Bop K} : Reads v E A M → a ∈ Y.forms D → Off Y.sites a →
    Reads v E (fun y => (Bop.val (a y)).submodulePreimage (A y)) (sub (v.jets E) ⊓ (v.onJets E a).submodulePreimage M)

namespace Reads
variable {v : Y.Vertex} {A B : Y.Pt → K.Mod Unit} {M N : K.Mod (Fin (Y.dim E))}

theorem exists_solved (h : v.Reads E A M) : ∃ X, IsSolved X ∧ (fun y => X (.point y)) = A ∧ X (.jets v E) = M := by
  induction h with
  | top => exact ⟨_, .top, by simp, rfl⟩
  | bot => exact ⟨_, .act .top 0, by simp, by simp⟩
  | ball t => exact ⟨_, .act .lat (Y.constOff _ (Bop.on_power _ t)), funext fun y => by rw [Rep.op_power]; simp, by rw [Rep.op_power]; simp⟩
  | sup _ _ a b =>
    obtain ⟨⟨X, x, rfl, rfl⟩, Z, z, rfl, rfl⟩ := And.intro a b
    exact ⟨fun ρ => X ρ ⊔ Z ρ, .combine 1 1 0 0 x z (by simp [Lin.Sub.mem_sup]), rfl, rfl⟩
  | inf _ _ a b =>
    obtain ⟨⟨X, x, rfl, rfl⟩, Z, z, rfl, rfl⟩ := And.intro a b
    exact ⟨fun ρ => X ρ ⊓ Z ρ, .combine 1 0 1 1 x z (by simp), rfl, rfl⟩
  | act _ h o i =>
    obtain ⟨X, x, rfl, rfl⟩ := i
    exact ⟨_, x.act ⟨_, ⟨_, h⟩, o⟩, by simp [Rep.op], rfl⟩
  | preact _ h o i =>
    obtain ⟨X, x, rfl, rfl⟩ := i
    exact ⟨fun ρ => sub ρ.V ⊓ (ρ.op ⟨_, ⟨_, h⟩, o⟩).submodulePreimage (X ρ), .combine 1 0 ⟨_, ⟨_, h⟩, o⟩ 1 .top x (by simp [mem_preact]), by simp [Rep.op], rfl⟩

theorem len_eq (h : v.Reads E A M) (s t) : len (M ⊓ ball s) (ball t) = rk (Y.frame E) * v.mean fun y => len (A y ⊓ ball s) (ball t) := by
  obtain ⟨X, x, rfl, rfl⟩ := h.exists_solved
  exact (x.exact_len s t).eq (bdd_len_inf_ball (ι := Unit) ..)

theorem rk_eq (h : v.Reads E A M) : rk (span M) = rk (Y.frame E) * v.mean fun y => rk (span (A y)) := by
  obtain ⟨X, x, rfl, rfl⟩ := h.exists_solved
  exact x.exact_rk.eq (Bdd.rk (ι := Unit) _)

theorem le (h : v.Reads E A M) : M ≤ sub (v.jets E) := by obtain ⟨X, x, -, rfl⟩ := h.exists_solved; exact x.le _

protected theorem twist (h : v.Reads E A M) (t) : v.Reads E (fun y => twist t (A y)) (twist t M) := by
  simpa [onJets, v.value_const, diag_scalarMap] using h.act (Y.const_mem (Bop.power K t).1) .pw

theorem finsetSup {α : Type*} {A : α → Y.Pt → K.Mod Unit} {M} (h : ∀ j, v.Reads E (A j) (M j)) (s : Finset α) :
    v.Reads E (fun y => s.sup (A · y)) (s.sup M) := by
  induction s using Finset.cons_induction with
  | empty => exact bot
  | cons j _ _ i => simpa only [Finset.sup_cons] using (h j).sup i

theorem finsetInf {α : Type*} {A : α → Y.Pt → K.Mod Unit} {M} (h : ∀ j, v.Reads E (A j) (sub (v.jets E) ⊓ M j)) (s : Finset α) :
    v.Reads E (fun y => s.inf (A · y)) (sub (v.jets E) ⊓ s.inf M) := by
  induction s using Finset.cons_induction with
  | empty => simpa using top
  | cons j _ _ i => simpa only [Finset.inf_cons, ← inf_inf_distrib_left] using (h j).inf i
end Reads
end Frames.List

end SteinbergForms.Filling
