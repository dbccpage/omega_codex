import Gln.GaussianModel.RankTwo.Planes.BoundedLines.ReductionModInteger
import Gln.GaussianModel.RankTwo.Lattices.DegreeOnePrimes

noncomputable section
namespace RankTwoForms.Planes.Bounded
open GaussianFoundations Maass Lin.Sub Reduction Filter Real
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {Q : Width τ} {L K : Lin} [World L] [Ranked K] {W : AllFields τ L} {F : Frame W Q} {φ : Spec L K} {ι ι' ι'' : τ → Type}
  {κ κ' κ'' μ : Type} [Finite κ] [Finite κ'] [Finite κ''] [Finite μ]

theorem graph_eq {f : L.Map κ κ'} {g : K.Map κ κ'} (r : Reduces φ f g) : φ f.graph = g.graph := by
  ext x
  rw [← Sum.elim_comp_inl_inr x]
  exact (r.rel_iff (fun _ _ => Lin.Map.rel_graph) ..).trans Lin.Map.rel_graph.symm

theorem range_eq {f : L.Map κ κ'} {g : K.Map κ κ'} (r : Reduces φ f g) : g.range = (φ f.graph).map .snd := by ext; rw [graph_eq r, mem_map_snd]; simp

variable (F φ) in
structure Window where
  primes : τ → Finset RayPrime
  k : ℕ
  principal (i) : ∀ p ∈ primes i, p.Principal
  coprime (i) : (primes i : Set RayPrime).Pairwise fun p q => IsCoprime (p.gen ^ k) (q.gen ^ k)
  modular : Modular F (fun i => ∏ p ∈ primes i, p.gen ^ k) φ

namespace Window
variable (M : Window F φ)

abbrev Res (p : RayPrime) := ZMod (p.1 ^ M.k)

abbrev Fam (ι' ι : τ → Type) := ∀ i p, Matrix (ι' i) (ι i) (M.Res p)

abbrev fam (a : ∀ i, Matrix (ι' i) (ι i) FldInt) : M.Fam ι' ι := fun i p => (a i).map (p.residuePow M.k)

structure Lifts (a₀ : ∀ i, Matrix (ι' i) (ι i) FldInt) (a : M.Fam ι' ι) : Prop where
  small : Small a₀
  eq : ∀ᶠ i in τ.𝒰, ∀ p ∈ M.primes i, M.fam a₀ i p = a i p

variable {M} in
theorem Lifts.adm {a₀} {a : M.Fam ι' ι} (l : M.Lifts a₀ a) : Entries Adm (cast a₀) := l.small.adm W

theorem exists_lifts (a : M.Fam ι' ι) : ∃ a₀, M.Lifts a₀ a := by
  choose c e using fun i u v => Ideal.exists_forall_sub_mem_ideal (I := fun p : M.primes i => .span {p.1.gen ^ M.k})
    (fun p q n => (Ideal.isCoprime_span_singleton_iff ..).2 (M.coprime i p.2 q.2 (mod_cast n))) fun p => (a i p u v).val
  obtain ⟨b, s, q⟩ := M.modular.moderate.exists_small c
  refine ⟨b, s, .of_forall fun i p m => Matrix.ext fun u v => ?_⟩
  have := M.principal i p m
  simpa [sub_eq_zero] using p.residuePow_eq_zero.2 (dvd_sub (Ideal.mem_span_singleton.1 (e i u v ⟨p, m⟩)) ((Finset.dvd_prod_of_mem _ m).trans (q i u v)))

variable [∀ i, Fintype (ι i)] [∀ i, Fintype (ι' i)] [∀ i, Fintype (ι'' i)] (A : Space Q ι κ) (B : Space Q ι' κ') (C : Space Q ι'' κ'')

theorem exists_op (a : M.Fam ι' ι) : ∃ g : K.Map κ κ', ∀ a₀, M.Lifts a₀ a → Reduces φ (F.op A B (cast a₀)) g := by
  obtain ⟨b, l⟩ := M.exists_lifts a
  refine (M.modular.reduces A B l.small).imp fun g r b' l' => M.modular.congr l.small l'.small ?_ r
  filter_upwards [l.eq, l'.eq] with i e e' u v
  refine Finset.prod_dvd_of_coprime (M.coprime i) fun p m => ?_
  have := M.principal i p m
  rw [← p.residuePow_eq_zero, map_sub, sub_eq_zero]
  exact congr($((e' p m).trans (e p m).symm) u v)

def op : M.Fam ι' ι →+ K.Map κ κ' := .mk' (fun a => (M.exists_op A B a).choose) fun a b => by
  obtain ⟨a₀, l⟩ := M.exists_lifts a
  obtain ⟨b₀, l'⟩ := M.exists_lifts b
  have r := (M.exists_op A B (a + b)).choose_spec (a₀ + b₀) ⟨l.small.add l'.small, by
    filter_upwards [l.eq, l'.eq] with i e e' p m; ext; simp [← e p m, ← e' p m]⟩
  rw [show cast (a₀ + b₀) = fun i => cast a₀ i + cast b₀ i by ext; simp, F.op_add A B l.adm l'.adm] at r
  exact DFunLike.coe_injective (r.unique (((M.exists_op A B a).choose_spec _ l).add ((M.exists_op A B b).choose_spec _ l')))

variable {M} in
theorem Lifts.reduces {a₀} {a : M.Fam ι' ι} (l : M.Lifts a₀ a) : Reduces φ (F.op A B (cast a₀)) (M.op A B a) := (M.exists_op A B a).choose_spec _ l

theorem reduces {a} (h : Small a) : Reduces φ (F.op A B (cast a)) (M.op A B (M.fam a)) := Lifts.reduces A B ⟨h, by simp⟩

theorem op_congr {a b : M.Fam ι' ι} (e : ∀ᶠ i in τ.𝒰, ∀ p ∈ M.primes i, a i p = b i p) : M.op A B a = M.op A B b := by
  obtain ⟨a₀, l⟩ := M.exists_lifts a
  exact DFunLike.coe_injective ((l.reduces A B).unique (Lifts.reduces A B ⟨l.small, by filter_upwards [e, l.eq] with i e l p m using (l p m).trans (e p m)⟩))

theorem op_op (a b x) : M.op B C b (M.op A B a x) = M.op A C (fun i p => b i p * a i p) x := by
  obtain ⟨a₀, l⟩ := M.exists_lifts a
  obtain ⟨b₀, l'⟩ := M.exists_lifts b
  have r := Lifts.reduces (M := M) A C (a := fun i p => b i p * a i p) ⟨l'.small.mul B.poly l.small, by
    filter_upwards [l.eq, l'.eq] with i e e' p m; rw [← e p m, ← e' p m]; exact Matrix.map_mul⟩
  rw [cast_mul, ← F.op_comp A B C l'.adm l.adm] at r
  exact congrFun (((l'.reduces B C).comp (l.reduces A B)).unique r) x

theorem op_mem (a x) : M.op A B a x ∈ φ (F.sub B) :=
  let ⟨_, l⟩ := M.exists_lifts a
  (l.reduces A B).mapsTo (X := ⊤) (fun x _ => F.op_mem A B l.adm x) x (by simp)

theorem op_mem_pow (a) {Y : L.Sub Unit} (o : On F.sitesᶜ Y) {x} (m : x ∈ (φ Y).pow κ) : M.op A B a x ∈ (φ Y).pow κ' := by
  obtain ⟨_, l⟩ := M.exists_lifts a
  rw [← Lax.map_pow] at m ⊢
  exact (l.reduces A B).mapsTo (fun x => F.op_mem_pow A B l.adm (F.stable o)) x m

theorem rk_tens (a) {Y : L.Sub μ} (b : Bdl Y) (o : On F.sitesᶜ Y) : rk ((φ Y).tens (M.op A B a).range) = rk Y * rk (M.op A B a).range := by
  obtain ⟨a₀, l⟩ := M.exists_lifts a
  rw [range_eq (l.reduces A B), ← tens_comm, rk_reindex, mul_comm]
  exact M.modular.multiplies _ (F.bdl_hasMap_op A B l.adm) b (by rw [compl_compl]; exact F.on_op A B l.adm) o

theorem mem_of_rows {J : Type} [Fintype J] {γ : J → τ → Type} [∀ j i, Fintype (γ j i)] (C : ∀ j, Space Q (γ j) κ'') (b : ∀ j, M.Fam (γ j) ι) {a : M.Fam ι' ι}
    {Y : L.Sub Unit} (o : On F.sitesᶜ Y) {x} (m : ∀ j, M.op A (C j) (b j) x ∈ (φ Y).pow κ'')
    (h : ∀ᶠ i in τ.𝒰, ∀ p ∈ M.primes i, ∀ u, a i p u ∈ Submodule.span (M.Res p) (.range fun w : Σ j, γ j i => b w.1 i p w.2)) :
    M.op A B a x ∈ (φ Y).pow κ' := by
  have := fun i p u => (Submodule.mem_span_range_iff_exists_fun (M.Res p) (v := fun w : Σ j, γ j i => b w.1 i p w.2) (x := a i p u)).1
  choose! c e using this
  rw [M.op_congr A B (b := ∑ j, fun i p => (Matrix.of fun u w => c i p u ⟨j, w⟩) * b j i p), map_sum, Lin.Map.sum_apply]
  · exact sum_mem fun j _ => M.op_op A (C j) B .. ▸ M.op_mem_pow _ _ _ o (m j)
  · filter_upwards [h] with i h p n
    ext u v; rw [← e i p u (h p n u)]; simp [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_sigma]

def const (c : FldInt) : K.Map Unit Unit := M.op (.block Q) (.block Q) (M.fam fun _ => c • 1)

theorem reduces_const (c) : Reduces φ (Bounded.const F (intEmb c)) (M.const c) := by
  have := M.reduces (.block Q) (.block Q) (Small.one.smul c)
  rwa [← sc_eq] at this

theorem reduces_form {μ : Type} [Fintype μ] (c : μ → FldInt) : Reduces φ (form fun m => Bounded.const F (intEmb (c m))) (form (M.const <| c ·)) := by
  simpa [funext form_apply] using Reduces.sum (s := .univ) fun m _ => (M.reduces_const (c m)).comp (.mat (.pull fun _ => m))

theorem op_smul (c a x k) : M.op A B (fun i p => p.residuePow M.k c • (a : M.Fam ι' ι) i p) x k = M.const c (fun _ => M.op A B a x k) () := by
  obtain ⟨a₀, l⟩ := M.exists_lifts a
  have r := Lifts.reduces (M := M) A B (a := fun i p => p.residuePow M.k c • a i p) ⟨l.small.smul c, l.eq.mono fun i e p m => by ext; simp [← e p m]⟩
  rw [cast_smul] at r
  exact congrFun₂ (r.unique (reduces_smul (.const _) l.small (M.reduces_const c) (l.reduces A B))) x k

include M

theorem map_preimage {f : L.Map κ κ'} {g : K.Map κ κ'} {Y} (r : Reduces φ f g) (n : Neutral f.graph) (y : Neutral Y) : φ (f.preimage Y) = g.preimage (φ Y) := by
  have e {L : Lin} (f : L.Map κ κ') (Y) : f.preimage Y = (f.graph ⊓ Y.comap .snd).map .fst := by
    ext; rw [mem_map_fst]; simp [Lin.Sub.Rel, Lin.Map.mem_graph]
  rw [e, e, M.modular.specialisationCondition.map_eq _ (by in_class), M.modular.specialisationCondition.inf_comap _ n y, graph_eq r]

theorem map_finsetInf {α : Type*} (s : Finset α) {Y : α → L.Sub κ} (y : ∀ a, Neutral (Y a)) : φ (s.inf Y) = s.inf fun a => φ (Y a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.inf_cons, Finset.inf_cons, ← ih, M.modular.specialisationCondition.inf_eq (y a) (by in_class)]

end Window
end RankTwoForms.Planes.Bounded
