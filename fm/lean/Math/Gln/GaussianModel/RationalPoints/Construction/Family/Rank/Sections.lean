import Gln.GaussianModel.RationalPoints.Construction.Family.Rank.Forms
import Gln.GaussianModel.RationalPoints.Scalars.Basic
import Gln.GaussianModel.RationalPoints.Scalars.Matrix

noncomputable section
namespace GaussianFoundations.Points.Construction
open Filter Module Lin.Sub
variable {k : Type} [Field k] {X : Type} [Variety k X] {ι κ : Type} [Finite ι] [Finite κ] {L : Lin} [Ranked L] [Module k L.M] [Linear k L]
  {d e : Idx X →₀ ℕ} {A : X → Matrix ι κ k} {N : L.Sub κ} {r : ℝ} {p : X} {D : Set X}

namespace Nodes
variable (G : Nodes d)

open Classical in
def pair (φ : Dual k (X → k)) : Matrix ι (G.I × ι) k := .of fun i b => if b.2 = i then φ (G.fn b.1) else 0

def ev (q : X) : Matrix ι (G.I × ι) k := G.pair (.proj q)

def stack (A : X → Matrix ι κ k) : Matrix (G.I × ι) κ k := .of fun b => A (G.pt b.1) b.2

omit [Finite ι] in
theorem isForm_ev (i : ι) (b) : IsForm d (G.ev · i b) := by
  by_cases e : b.2 = i <;> simp [ev, pair, e, G.isForm, IsForm.zero]

theorem act_ev {V : Type} [AddCommGroup V] [Module k V] (q) (x : G.I × ι → V) : act (G.ev q) x = ∑ b, G.fn b q • fun i => x (b, i) := by
  classical
  have := Fintype.ofFinite ι
  ext; simp [act_apply, ev, pair, Fintype.sum_prod_type]

theorem pair_stack (h : ∀ a i, IsForm d (A · a i)) (φ) : scalarComp (G.pair φ) (G.stack A) = .of fun a i => φ (A · a i) := by
  classical
  have := Fintype.ofFinite ι
  ext a i
  rw [Matrix.of_apply, ← G.sum (h a i)]
  simp [scalarComp_eq_mul, Matrix.mul_apply, pair, stack, Fintype.sum_prod_type, mul_comm]

theorem ev_stack (h : ∀ a i, IsForm d (A · a i)) (q) : scalarComp (G.ev q) (G.stack A) = A q := G.pair_stack h _

theorem rk_pi_le {Y : G.I → L.Sub ι} (h : ∀ b, rk (Y b) ≤ r) : rk (pi Y) ≤ formDim d * r := by
  simpa [G.card] using Finset.sum_le_sum (s := .univ) fun b _ => h b

theorem rk_le {Z : L.Sub (G.I × ι)} (h : ∀ b, rk (Z.scalarMap₂ (G.ev (G.pt b))) ≤ r) : rk Z ≤ formDim d * r := by
  refine (rk_mono fun x m => mem_pi.2 fun b => mem_scalarMap.2 ⟨x, m, ?_⟩).trans (G.rk_pi_le h)
  rw [act_ev, Fintype.sum_eq_single b fun c n => by simp [G.other n], G.self, one_smul]

theorem exists_sections [Ground k] (G : Nodes (d + e)) (h : ∀ a i, IsForm d (A · a i)) (N : L.Sub κ) (p : X) :
    ∃ Z : L.Sub (G.I × ι), formDim e * rk (N.scalarMap₂ (A p)) ≤ rk Z ∧ ∀ q, Z.scalarMap₂ (G.ev q) ≤ N.scalarMap₂ (A q) := by
  let S (u : X → k) := N.scalarMap₂ (G.stack fun q => .of fun a i => A q a i * u q)
  have val {u φ c q} (hu : IsForm e u) (H : ∀ a, IsForm d a → φ (a * u) = c * a q) : (S u).scalarMap₂ (G.pair φ) = N.scalarMap₂ (c • A q) := by
    rw [← scalarMap_scalarComp, G.pair_stack (by exact fun a i => (h a i).mul hu)]
    congr 1; ext a i; exact H _ (h a i)
  suffices ∀ n : ℕ, ∀ U ≤ forms e, n ≤ finrank k U → ∃ Z, n * rk (N.scalarMap₂ (A p)) ≤ rk Z ∧ ∀ Z', (∀ u ∈ U, S u ≤ Z') → Z ≤ Z' by
    obtain ⟨Z, l, m⟩ := this _ _ le_rfl le_rfl
    refine ⟨Z, l, fun q => scalarMap_le_iff_le_scalarComap.2 (m _ fun u hu => scalarMap_le_iff_le_scalarComap.1 ?_)⟩
    rw [ev, val (c := u q) (q := q) hu fun _ _ => mul_comm .., scalarMap_le_iff_le_scalarComap]
    exact fun x m => mem_scalarComap.2 (smul_act (A q) x _ ▸ smul_mem _ _ (act_mem_scalarMap _ m))
  intro n
  induction n with
  | zero => exact fun _ _ _ => ⟨⊥, by simp⟩
  | succ n ih =>
    intro U l dim
    have := Submodule.finiteDimensional_of_le l
    obtain ⟨φ, ψ, ⟨u, hu, o⟩, H⟩ := exists_leading d p l (by rintro rfl; simp at dim)
    have v {u} (hu : u ∈ U) := val (l hu) fun a h => H a h u hu
    obtain ⟨Z, a, m⟩ := ih ((LinearMap.ker (ψ ∘ₗ U.subtype)).map U.subtype) ((U.map_subtype_le _).trans l) (by
      have := (ψ ∘ₗ U.subtype).finrank_range_add_finrank_ker
      have := (LinearMap.range (ψ ∘ₗ U.subtype)).finrank_le.trans (finrank_self k).le
      rw [Submodule.finrank_map_subtype_eq]; omega)
    refine ⟨Z ⊔ S u, ?_, fun Z' h => sup_le (m _ fun u hu => h u (U.map_subtype_le _ hu)) (h u hu)⟩
    have b : Z ≤ (Z ⊔ S u) ⊓ scalarKer (G.pair φ) := le_inf le_sup_left (m _ (by
      rintro _ ⟨u, z, rfl⟩
      exact scalarMap_le_iff_le_scalarComap.1 ((v u.2).trans_le (by simp [show ψ u = 0 from z]))))
    have c := scalarMap₂_mono (G.pair φ) (le_sup_right : S u ≤ Z ⊔ S u)
    rw [v hu, scalarMap_smul _ _ o] at c
    push_cast; linarith [rk_mono b, rk_mono c, rk_kexact (G.pair φ) (Z ⊔ S u)]

theorem exists_ker_sections (G : Nodes e) (h : ∀ a i, IsForm d (A · a i)) (l : ∀ q, rk (N.scalarMap₂ (A q)) ≤ r) :
    ∃ Z : L.Sub (G.I × κ), formDim e * rk N ≤ rk Z + formDim (d + e) * r ∧ ∀ q, Z.scalarMap₂ (G.ev q) ≤ N ⊓ scalarKer (A q) := by
  have := Fintype.ofFinite κ
  obtain ⟨H⟩ : Nonempty (Nodes (d + e)) := inferInstance
  let T := H.stack fun q => A q * G.ev (ι := κ) q
  have m (q) {x} (m : x ∈ N.right G.I) : act (G.ev q) x ∈ N := G.act_ev q x ▸ sum_mem fun b _ => smul_mem _ _ (mem_right.1 m b)
  refine ⟨N.right G.I ⊓ scalarKer T, ?_, fun q => scalarMap_le_iff_le_scalarComap.2 fun x hx => ⟨m q hx.1, ?_⟩⟩
  · have a : (N.right G.I).scalarMap₂ T ≤ pi fun b => N.scalarMap₂ (A (H.pt b)) :=
      scalarMap_le_iff_le_scalarComap.2 fun x hx => mem_scalarComap.2 (mem_pi.2 fun b => mem_scalarMap.2 ⟨_, m (H.pt b) hx, (act_mul ..).symm⟩)
    have b := rk_kexact T (N.right G.I)
    rw [rk_right, Nat.card_eq_fintype_card, G.card] at b
    linarith [rk_mono a, H.rk_pi_le fun b => l (H.pt b)]
  · have := congrArg (act · x) (H.ev_stack (A := fun q => A q * G.ev (ι := κ) q) (fun a i => .sum fun j _ => (h a j).mul (G.isForm_ev j i)) q)
    have z : act T x = 0 := hx.2
    exact (act_mul ..).symm.trans (by simpa [T, z] using this.symm)

end Nodes

variable [Ground k]

theorem ZDense.rk_le_of_forms (z : ZDense D) (h : ∀ a i, IsForm d (A · a i)) (l : ∀ q ∈ D, rk (N.scalarMap₂ (A q)) ≤ r) (p) : rk (N.scalarMap₂ (A p)) ≤ r := by
  refine le_of_forall_pos_le_add fun ε pos => ?_
  obtain ⟨e, g⟩ := exists_formDim_mul_le d (z.nonempty.elim fun q m => (rk_nonneg _).trans (l q m)) pos
  obtain ⟨G, m⟩ := z.exists_nodes (d + e)
  obtain ⟨Z, a, b⟩ := G.exists_sections h N p
  exact le_of_mul_le_mul_left (a.trans ((G.rk_le fun i => (rk_mono (b _)).trans (l _ (m i))).trans g)) (mod_cast formDim_pos e)

theorem exists_smul_isForm (h : ∀ a i, RegularAt (A · a i) p) : ∃ d b, IsForm d b ∧ b p ≠ 0 ∧ ∀ a i, IsForm d fun q => (b q • A q) a i :=
  let ⟨d, b, f, n, h⟩ := RegularAt.exists_common fun c : ι × κ => h c.1 c.2; ⟨d, b, f, n, fun a i => h (a, i)⟩

theorem ZDense.rk_le (z : ZDense D) (h : ∀ a i, RegularAt (A · a i) p) (l : ∀ q ∈ D, rk (N.scalarMap₂ (A q)) ≤ r) : rk (N.scalarMap₂ (A p)) ≤ r := by
  obtain ⟨d, b, f, n, h⟩ := exists_smul_isForm h
  rw [← scalarMap_smul _ _ n]
  exact (z.inter f n).rk_le_of_forms h (fun q m => by rw [scalarMap_smul _ _ m.2]; exact l q m.1) p

theorem le_general_of_dense {f : X → ℝ} {c : ℝ} (h : ∀ {D r}, ZDense D → (∀ q ∈ D, f q ≤ r) → c ≤ r) : ∀ᶠ q in general X, c ≤ f q := by
  have (r : ℚ) : ∀ᶠ q in general X, f q < r → c ≤ r := eventually_imp_distrib_right.2 fun f => h (zDense_of_frequently f) fun _ m => le_of_lt m
  exact (eventually_countable_forall.2 this).mono fun _ => le_of_forall_lt_rat_imp_le

theorem rk_le_general (h : ∀ a i, RegularAt (A · a i) p) (N : L.Sub κ) : ∀ᶠ q in general X, rk (N.scalarMap₂ (A p)) ≤ rk (N.scalarMap₂ (A q)) :=
  le_general_of_dense (·.rk_le h)

theorem rk_le_general_of_forms (h : ∀ a i, IsForm d (A · a i)) (N : L.Sub κ) (p) : ∀ᶠ q in general X, rk (N.scalarMap₂ (A p)) ≤ rk (N.scalarMap₂ (A q)) :=
  le_general_of_dense (·.rk_le_of_forms h · p)

theorem Nodes.rk_le_general (G : Nodes d) (Z : L.Sub (G.I × ι)) : ∀ᶠ q in general X, rk Z ≤ formDim d * rk (Z.scalarMap₂ (G.ev q)) :=
  (eventually_all.2 fun b => rk_le_general_of_forms G.isForm_ev Z (G.pt b)).mono fun _ => G.rk_le

theorem ZDense.regular (z : ZDense D) (h : ∀ a i, RegularAt (A · a i) p) : ZDense {q ∈ D | ∀ a i, RegularAt (A · a i) q} :=
  let ⟨d, b, f, n, h⟩ := exists_smul_isForm h; (z.inter f n).mono fun _ m => ⟨m.1, fun a i => ⟨d, b, f, m.2, h a i⟩⟩

end GaussianFoundations.Points.Construction
