import Gln.GaussianModel.AllRanks.Variety.Ultrapowers
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.StableRanks.MatrixPowersWords

noncomputable section

namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent Filter Topology Set

def IsFinal (K : Type) [OpField K] : Prop := ∀ ⦃ι : Type⦄ ⦃F : ι → Type⦄ [∀ i, OpField (F i)] (j : ∀ i, K →ₒ F i),
  ∃ (R : Type) (_ : OpField R) (e : K →ₒ R), ∀ i, ∃ f : F i →ₒ R, ∀ a, f (j i a) = e a

namespace Final
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology
open Grand.Variety hiding Fam preField tendsto_norm_lim

variable {I : Type} {R : I → Type} [∀ i, OpField (R i)] {U : Ultrafilter I}

theorem lies_at {A : I → Type} [∀ i, MulAction 𝔖 (A i)] {S} {x : ∀ i, A i} (l : Lies S x) (i) : Lies S (x i) := l.of fun _ e => congrFun e i

scoped instance instMulSemiringActionSymForall_gaussianModel_1 : MulSemiringAction 𝔖 (∀ i, R i) where
  smul_one g := funext fun _ => smul_one g
  smul_mul g _ _ := funext fun _ => smul_mul' g ..

variable (R) in
abbrev Fam : Type := onSites (∀ i, R i) univ

instance : MulSemiringAction 𝔖 (Fam R) where
  smul g x := ⟨g • x.1, (x.2.image g).mono (subset_univ _)⟩
  one_smul x := Subtype.ext (one_smul 𝔖 x.1)
  mul_smul g h x := Subtype.ext (mul_smul g h x.1)
  smul_zero g := Subtype.ext (smul_zero g)
  smul_add g x y := Subtype.ext (smul_add g x.1 y.1)
  smul_one g := Subtype.ext (smul_one g)
  smul_mul g x y := Subtype.ext (smul_mul' g x.1 y.1)

instance : Nominal (Fam R) := ⟨fun x => Lies.of (x := x.1) x.2 fun _ e => Subtype.ext e⟩

theorem tendsto_norm_lim (x : ∀ i, R i) : Tendsto (fun i => ‖x i‖) U (𝓝 (limUnder U fun i => ‖x i‖)) :=
  tendsto_nhds_limUnder <| ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).ultrafilter_le_nhds' (U.map fun i => ‖x i‖)
    (Ultrafilter.mem_map.2 (univ_mem' fun _ => ⟨norm_nonneg _, GaussianFoundations.Laurent.rank_le_one _⟩))).imp fun _ => And.right

variable (U R) in
def preField : PreField (Fam R) :=
  have at' {x y : Fam R} (h : x = y) i : x.1 i = y.1 i := by rw [h]
  have ap {x y : Fam R} (h : x ⫫ y) i : x.1 i ⫫ y.1 i := ((h.symm.of fun _ e => at' e i).symm).of fun _ e => at' e i
  have t := tendsto_norm_lim (R := R) (U := U)
  { rank x := limUnder U fun i => ‖x.1 i‖
    one := Tendsto.limUnder_eq (by simp)
    add_le x y := le_of_tendsto_of_tendsto' (t _) ((t x).add (t y)) fun _ => norm_add_le ..
    mul_le_left _ _ := le_of_tendsto_of_tendsto' (t _) (t _) fun _ => rank_mul_le_left ..
    mul_le_right _ _ := le_of_tendsto_of_tendsto' (t _) (t _) fun _ => rank_mul_le_right ..
    add {e f} a b c d := (((t e).add (t f)).congr fun i => (rank_add (at' a i) (at' b i) (at' c i) (at' d i)).symm).limUnder_eq
    regular x ε p := by
      obtain ⟨y, l, e⟩ := Family.choice (P := fun i (y : R i) => x.1 i * y * x.1 i = x.1 i) x.2 (fun i => OpField.regular _)
        fun g i y h e => by simpa [h] using congrArg (g • ·) e
      obtain ⟨y, e⟩ : ∃ y, x * y * x = x := ⟨⟨y, l⟩, Subtype.ext (funext e)⟩
      exact ⟨y * x * y, by linear_combination (norm := noncomm_ring) y * e * (y * x * y + y), (Tendsto.limUnder_eq (by simp only [← mul_assoc, e]; simp)).trans_lt p⟩
    lies := Nominal.lies
    commute h := Subtype.ext (funext fun i => (ap h i).commute)
    tensor {e f} _ _ h := (((t e).mul (t f)).congr fun i => (ap h i).rank_mul.symm).limUnder_eq
    exists_fraction := by
      obtain ⟨x, l, e⟩ := Family.choice_on (P := fun i (x : R i) => ‖x‖ = 2⁻¹) countable_empty
        (fun i => let ⟨E, _, r, _⟩ := Tuples.Stable.exists_units (R i) countable_empty 1; ⟨_, (r 0 0).trans (by norm_num)⟩) fun _ _ _ _ => by simp
      exact ⟨⟨x, l⟩, by simp only [e, tendsto_const_nhds.limUnder_eq]; norm_num⟩
    swaps g T x c f := by
      obtain ⟨S, -, s, l⟩ := (lies_pi.2 fun n => (x n).2).exists_countable
      obtain ⟨θ, k, e⟩ := Family.choice_on (P := fun i (θ : R i × R i) => θ.1 * θ.2 = 1 ∧ Lies Tᶜ θ.1 ∧ ∀ n, θ.1 * (x n).1 i = g • (x n).1 i * θ.1)
        (c.union (s.union (s.image g))) (fun i => let ⟨θ, u, l, e⟩ := OpField.swaps g T (fun n => (x n).1 i) c f; ⟨(θ, _), u.mul_val_inv, l, e⟩)
        fun h f i θ ⟨u, o, e⟩ => ⟨by simp [← smul_mul', u], (o.image h).mono fun _ ⟨t, n, e⟩ m => n (h.injective ((f _ (.inl m)).trans e.symm) ▸ m), fun n => by
          simpa [(lies_at (l.apply n) i).fixed fun t m => f t (.inr (.inl m)), ((lies_at (l.apply n) i).image g).fixed fun t m => f t (.inr (.inr m))]
            using congrArg (h • ·) (e n)⟩
      obtain ⟨A, -, a, o⟩ := k.exists_countable
      refine ⟨⟨fun i => (θ i).1, Family.lies_of k fun _ _ => congrArg Prod.fst⟩, isUnit_iff_exists.2 ⟨⟨fun i => (θ i).2,
        Family.lies_of k fun _ _ => congrArg Prod.snd⟩, Subtype.ext (funext fun i => (e i).1), Subtype.ext (funext fun i => mul_eq_one_symm (e i).1)⟩,
        ⟨A ∩ Tᶜ, inter_subset_right, a.mono inter_subset_left, fun h f => ?_⟩, fun n => Subtype.ext (funext fun i => (e i).2.2 n)⟩
      exact Subtype.ext (funext fun i => ((lies_prod.1 (lies_at o i)).1.inter (e i).2.1).fixed f) }


inductive Term (V : Type) | var (v : V) | one | sub (s t : Term V) | mul (s t : Term V) | smul (g : Laurent.Sym) (t : Term V)

variable {k F V : Type} [OpField k] [OpField F]

@[simp] def Term.eval {A : Type} [Ring A] [SMul Laurent.Sym A] (v : V → A) : Term V → A
  | var x => v x | one => 1 | sub s t => s.eval v - t.eval v | mul s t => s.eval v * t.eval v | smul g t => g • t.eval v

theorem Term.map_eval {A A' : Type} [Ring A] [Ring A'] [SMul Laurent.Sym A] [SMul Laurent.Sym A'] (f : A →+* A') (h : ∀ (g : Laurent.Sym) x, f (g • x) = g • f x) (v) (t : Term V) :
    f (t.eval v) = t.eval (f <| v ·) := by induction t <;> simp [*]

theorem Term.exists_rename {W : Type} (f : V → W) : ∀ t : Term V, ∃ u : Term W, ∀ {F : Type} [OpField F] (v : W → F), u.eval v = t.eval (v <| f ·)
  | var x => ⟨var (f x), fun _ => rfl⟩
  | one => ⟨one, fun _ => rfl⟩
  | sub s t => let ⟨a, p⟩ := s.exists_rename f; let ⟨b, q⟩ := t.exists_rename f; ⟨a.sub b, by simp [p, q]⟩
  | mul s t => let ⟨a, p⟩ := s.exists_rename f; let ⟨b, q⟩ := t.exists_rename f; ⟨a.mul b, by simp [p, q]⟩
  | smul g t => let ⟨a, p⟩ := t.exists_rename f; ⟨a.smul g, by simp [p]⟩

structure System where
  sites : Set Site
  countable : sites.Countable
  bound : Term (ℕ ⊕ ℕ) → ℝ

variable (k) in
inductive Var | old (a : k) | new (s : System) (p : ℕ → Var) (n : ℕ)

variable {S T : Set (System × (ℕ → Var k))}

variable (S) in
def Var.IsAdmissibleVariable : Var k → Prop | old _ => True | new s p _ => (s, p) ∈ S

variable (S F) in
structure Solution where
  j : k →ₒ F
  v : Var k → F
  old (a) : v (.old a) = j a
  lies (s p n) : Lies s.sites (v (.new s p n))
  le {s p} : (s, p) ∈ S → ∀ t : Term _, ‖t.eval fun x => v (Sum.elim (.new s p) p x)‖ ≤ s.bound t

variable (S) in
def Consistent : Prop := (∀ P ∈ S, ∀ n, (P.2 n).IsAdmissibleVariable S) ∧ ∃ (F : Type) (_ : OpField F), Nonempty (Solution F S)

theorem exists_maximal : ∃ S, Maximal (Consistent (k := k)) S := by
  refine (zorn_subset_nonempty {S | Consistent (k := k) S} (fun c all chain ne => ?_) ∅
    ⟨by simp, k, ‹_›, ⟨.id k, fun | .old a => a | _ => 0, fun _ => rfl, fun s _ _ => show Lies s.sites (0 : k) from (lying k _).zero_mem, nofun⟩⟩).imp fun _ => And.right
  refine ⟨⋃₀ c, ⟨fun P ⟨S, m, i⟩ n => ?_, ?_⟩, fun _ => subset_sUnion_of_mem⟩
  · have := (all m).1 P i n
    generalize P.2 n = x at this; cases x; exacts [trivial, ⟨S, m, this⟩]
  choose R _ M using fun S : c => (all S.2).2
  replace M S := (M S).some
  have := ne.to_subtype; have : IsDirectedOrder c := ⟨chain.directedOn.directed_val⟩
  obtain ⟨U, late⟩ := Ultrafilter.exists_le (atTop : Filter c)
  let v (x : Var k) : Fam R := ⟨fun S => (M S).v x, by
    obtain a | ⟨s, p, n⟩ := x
    · exact (Nominal.lies a).of fun g e => funext fun S => by simpa [Solution.old] using congr((M S).j $e)
    exact ⟨s.sites, subset_univ _, s.countable, fun g f => funext fun S => ((M S).lies s p n).fixed f⟩⟩
  let f : k →+* Fam R := .mk' ⟨⟨(v <| .old ·), by ext; simp [v, Solution.old]⟩, fun _ _ => by ext; simp [v, Solution.old]⟩ fun _ _ => by ext; simp [v, Solution.old]
  let P := preField R U
  have norm (x : Fam R) : Tendsto (fun S => ‖x.1 S‖) U (𝓝 ‖P.of x‖) := P.rank_of x ▸ tendsto_norm_lim _
  refine ⟨P.Completion, inferInstance, ⟨⟨P.of.comp f, fun g a => .trans (congrArg P.of (Subtype.ext (funext fun S => show (M S).v (.old (g • a)) = g • (M S).v (.old a) by simp [Solution.old]) : _ = g • f a)) (P.of_smul g _),
    fun a => tendsto_nhds_unique (norm (v _)) (by simp [v, Solution.old])⟩, (P.of <| v ·), fun _ => rfl,
    fun s p n => ⟨_, le_rfl, s.countable, fun g f => (P.of_smul ..).symm.trans (congrArg _ (Subtype.ext (funext fun S => ((M S).lies s p n).fixed f)))⟩, fun ⟨S, m, i⟩ t => ?_⟩⟩
  rw [← t.map_eval P.of P.of_smul]
  exact le_of_tendsto (norm _) <| Eventually.filter_mono late <| (eventually_ge_atTop ⟨S, m⟩).mono fun T l =>
    (congrArg _ (t.map_eval ((Pi.evalRingHom R T).comp (Subring.subtype _) : Fam R →+* _) (fun _ _ => rfl) _)).trans_le ((M T).le (l i) t)

theorem exists_norm_eval_le_of_solution (h : Maximal Consistent S) (M : Solution F S) (p : ℕ → {x : Var k // x.IsAdmissibleVariable S}) (y : ℕ → F) : ∃ q : ℕ → {x : Var k // x.IsAdmissibleVariable S},
    ∀ {F' : Type} [OpField F'] (N : Solution F' S) (t : Term _), ‖t.eval (Sum.elim (N.v <| q ·) (N.v <| p ·))‖ ≤ ‖t.eval (Sum.elim y (M.v <| p ·))‖ := by
  classical
  obtain ⟨A, -, c, l⟩ := (Nominal.lies y).exists_countable
  let s : System := ⟨A, c, (‖·.eval (Sum.elim y (M.v <| p ·))‖)⟩
  suffices m : (s, fun n => (p n).1) ∈ S from ⟨fun n => ⟨.new s _ n, m⟩, fun N t => le_of_eq_of_le (by congr with (_ | _) <;> rfl) (N.le m t)⟩
  by_contra out
  let v := Function.extend (Var.new s (p ·)) y M.v
  have new n : v (.new s (p ·) n) = y n := Function.Injective.extend_apply (fun _ _ => by simp) ..
  have old {x} (l : x.IsAdmissibleVariable S) : v x = M.v x := Function.extend_apply' _ _ _ (by rintro ⟨_, rfl⟩; exact out l)
  have more {x : Var k} (l : x.IsAdmissibleVariable S) : x.IsAdmissibleVariable (insert (s, fun n => (p n).1) S) := by cases x; exacts [trivial, .inr l]
  refine out (h.mem_of_prop_insert ⟨forall_mem_insert.2 ⟨fun n => more (p n).2, fun P m n => more (h.1.1 P m n)⟩, F, ‹_›, ⟨M.j, v, fun a => (old (x := .old a) trivial).trans (M.old a), fun s' p' n => ?_, ?_⟩⟩)
  · by_cases e : ∃ m, Var.new s (p ·) m = .new s' p' n
    · obtain ⟨_, ⟨⟩⟩ := e; exact new _ ▸ l.apply _
    simpa only [v, Function.extend_apply' _ _ _ e] using M.lies ..
  rintro s' p' (⟨⟨⟩⟩ | m) t
  · exact le_of_eq (congrArg (‖t.eval ·‖) (funext (Sum.rec new fun n => old (p n).2)))
  exact le_of_eq_of_le (congrArg (‖t.eval ·‖) (funext (Sum.rec (fun n => old (x := .new s' p' n) m) fun n => old (h.1.1 _ m n)))) (M.le m t)

end Final

open Final in
theorem exists_final (k : Type) [OpField k] : ∃ (K : Type) (_ : OpField K) (_ : k →ₒ K), IsFinal K := by
  classical
  obtain ⟨S, h⟩ := exists_maximal (k := k)
  obtain ⟨F, _, ⟨M⟩⟩ := h.1.2
  let A := range fun x : {x : Var k // x.IsAdmissibleVariable S} => M.v x
  have real (p : ℕ → A) (y : ℕ → F) : ∃ q : ℕ → A, ∀ t : Term _, ‖t.eval (Sum.elim (q · |>.1) (p · |>.1))‖ ≤ ‖t.eval (Sum.elim y (p · |>.1))‖ := by
    choose x e using fun n => (p n).2
    obtain ⟨q, l⟩ := exists_norm_eval_le_of_solution h M x y
    exact ⟨fun n => ⟨_, q n, rfl⟩, by simpa only [e] using l M⟩
  have limit (p : ℕ → A) (y) : ∃ q ∈ A, ∀ t : Term ℕ, ‖q - t.eval (p · |>.1)‖ ≤ ‖y - t.eval (p · |>.1)‖ := by
    obtain ⟨q, l⟩ := real p fun _ => y
    refine ⟨_, (q 0).2, fun t => ?_⟩
    obtain ⟨u, e⟩ := t.exists_rename (Sum.inr (α := ℕ))
    simpa [e] using l (.sub (.var (.inl 0)) u)
  have closed (p : ℕ → A) (t : Term ℕ) : t.eval (p · |>.1) ∈ A := by
    obtain ⟨q, m, l⟩ := limit p (t.eval (p · |>.1))
    rwa [← show q = t.eval (p · |>.1) by simpa [sub_eq_zero] using l t]
  have base a : M.j a ∈ A := ⟨⟨.old a, trivial⟩, M.old a⟩
  have sub {a b} (x : a ∈ A) (y : b ∈ A) : a - b ∈ A := closed (fun n => if n = 0 then ⟨a, x⟩ else ⟨b, y⟩) (.sub (.var 0) (.var 1))
  have zero : 0 ∈ A := by simpa using base 0
  let K : Subring F := ⟨⟨⟨⟨A, fun {a b} x y => closed (fun n => if n = 0 then ⟨a, x⟩ else ⟨b, y⟩) (.mul (.var 0) (.var 1))⟩, by simpa using base 1⟩,
    fun x y => by simpa using sub x (sub zero y), zero⟩, fun x => by simpa using sub zero x⟩
  let _ : SMul Laurent.Sym K := ⟨fun g x => ⟨g • x.1, closed (fun _ => x) (.smul g (.var 0))⟩⟩
  let _ : MulSemiringAction Laurent.Sym K := { Subtype.val_injective.distribMulAction K.subtype.toAddMonoidHom fun _ _ => rfl with
    smul_one g := Subtype.ext (smul_one g), smul_mul g x y := Subtype.ext (smul_mul' g x.1 y.1) }
  have solve (p : ℕ → K) (y : ℕ → F) : ∃ q : ℕ → K, ∀ t : Term _, t.eval (Sum.elim y (p · |>.1)) = 0 → t.eval (Sum.elim (q · |>.1) (p · |>.1)) = 0 :=
    (real p y).imp fun _ l t e => by simpa [e] using l t
  let field : OpField K := {
    dist_eq x y := OpField.dist_eq x.1 y.1, norm_one := OpField.norm_one (R := F), rank_mul_le_left x y := rank_mul_le_left x.1 y.1, rank_mul_le_right x y := rank_mul_le_right x.1 y.1
    rank_add a b c d := Laurent.rank_add congr($a.1) congr($b.1) congr($c.1) congr($d.1)
    regular x := by
      obtain ⟨y, e⟩ := OpField.regular x.1; obtain ⟨q, l⟩ := solve (fun _ => x) fun _ => y
      exact ⟨q 0, Subtype.ext (sub_eq_zero.1 (l (.sub (.mul (.mul (.var (.inr 0)) (.var (.inl 0))) (.var (.inr 0))) (.var (.inr 0))) (sub_eq_zero.2 e)))⟩
    complete := IsClosed.completeSpace_coe (s := A) (hs := IsSeqClosed.isClosed fun p y m t => by
      obtain ⟨q, mem, l⟩ := limit (fun n => ⟨p n, m n⟩) y
      rwa [tendsto_nhds_unique t (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg (y := q))
        (fun n => by simpa only [dist_eq_norm'] using! l (.var n)) (tendsto_iff_dist_tendsto_zero.1 t)))])
    lies x := (Nominal.lies x.1).of fun _ e => Subtype.ext e
    tensor {x y} a := (OpField.tensor (x := x.1) (y := y.1) (((a.symm.of fun _ e => congr($e.1)).symm).of fun _ e => congr($e.1))).imp_left Subtype.ext
    exists_fraction := let ⟨a, r⟩ := OpField.exists_fraction (R := k); ⟨⟨_, base a⟩, by simpa using r⟩
    swaps g T x c f := by
      obtain ⟨θ, u, ⟨W, out, cW, fix⟩, e⟩ := OpField.swaps g T (x · |>.1) c f
      obtain ⟨q, l⟩ := solve x (·.casesOn θ fun _ => u.unit⁻¹.1)
      exact ⟨q 0, isUnit_iff_exists.2 ⟨q 1, Subtype.ext (sub_eq_zero.1 (l (.sub (.mul (.var (.inl 0)) (.var (.inl 1))) .one) (by simp))),
        Subtype.ext (sub_eq_zero.1 (l (.sub (.mul (.var (.inl 1)) (.var (.inl 0))) .one) (by simp)))⟩,
        ⟨W, out, cW, fun g f => Subtype.ext (sub_eq_zero.1 (l (.sub (.smul g (.var (.inl 0))) (.var (.inl 0))) (sub_eq_zero.2 (fix g f))))⟩,
        fun n => Subtype.ext (sub_eq_zero.1 (l (.sub (.mul (.var (.inl 0)) (.var (.inr n))) (.mul (.smul g (.var (.inr n))) (.var (.inl 0)))) (sub_eq_zero.2 (e n))))⟩ }
  let j₀ : k →ₒ K := ⟨M.j.toRingHom.codRestrict K base, fun g a => Subtype.ext (map_smul M.j g a), M.j.norm_map'⟩
  refine ⟨K, field, j₀, fun ι E _ j => ?_⟩
  have norm i {V} (v : V → K) (t : Term V) : ‖t.eval (j i <| v ·)‖ = ‖t.eval (v · |>.1)‖ :=
    (congrArg _ (t.map_eval (j i).toRingHom (j i).map_smul' v)).symm.trans (((j i).norm_map' _).trans (congrArg (‖·‖) (t.map_eval K.subtype (fun _ _ => rfl) v)))
  have point i (s : Finset (Σ i, E i)) : ∃ f : E i → K, (∀ (g : Laurent.Sym) x, g • x = x → g • f x = f x) ∧ (∀ a, ⟨i, j i a⟩ ∈ s → f (j i a) = a) ∧
      ∀ (x : Fin 3 → E i) (t : Term _), (∀ n, ⟨i, x n⟩ ∈ s) → t.eval x = 0 → t.eval (f <| x ·) = 0 := by
    let w (x : Var k) : K := if l : x.IsAdmissibleVariable S then ⟨M.v x, ⟨x, l⟩, rfl⟩ else 0
    have val {x} (l : x.IsAdmissibleVariable S) : (w x).1 = M.v x := by simp [w, l]
    let N : Solution (E i) S := ⟨(j i).comp j₀, (j i <| w ·), fun a => congrArg (j i) (Subtype.ext ((val (x := .old a) trivial).trans (M.old a))),
      fun s p n => (j i).lies_iff.2 ((M.lies s p n).of fun g e => by simp only [w]; split; exacts [Subtype.ext e, smul_zero g]), fun {s p} m t => (norm ..).trans_le <|
      le_of_eq_of_le (congrArg (‖t.eval ·‖) (funext (Sum.rec (fun n => val (x := .new s p n) m) fun n => val (h.1.1 _ m n)))) (M.le m t)⟩
    obtain ⟨y, all⟩ := countable_iff_exists_subset_range.1 (s.countable_toSet.preimage (sigma_mk_injective (i := i)))
    choose! index eq using fun x (m : ⟨i, x⟩ ∈ s) => all m
    replace eq {x} := eq x
    choose p e using fun n => (Function.invFun (j i) (y n)).2
    obtain ⟨q, l⟩ := exists_norm_eval_le_of_solution h N p y
    let f x : K := if ⟨i, x⟩ ∈ s then ⟨_, q (index x), rfl⟩ else 0
    have law (x : Fin 3 → E i) (t : Term _) (m : ∀ n, ⟨i, x n⟩ ∈ s) (z : t.eval x = 0) : t.eval (f <| x ·) = 0 := by
      obtain ⟨u, k⟩ := t.exists_rename fun n => Sum.inl (β := ℕ) (index (x n))
      exact Subtype.ext ((t.map_eval K.subtype (fun _ _ => rfl) _).trans (by simpa [k, f, m, eq (m _), z] using l M u))
    refine ⟨f, fun g x e => ?_, fun a m => Subtype.ext ?_, law⟩
    · by_cases m : ⟨i, x⟩ ∈ s
      exacts [sub_eq_zero.1 (law (fun _ => x) (.sub (.smul g (.var 0)) (.var 0)) (fun _ => m) (sub_eq_zero.2 e)), by simp [f, m]]
    have k : M.v (p (index (j i a))) = a := (e _).trans (by rw [eq m, Function.leftInverse_invFun (j i).injective])
    simpa [f, m, eq m, k, N, Subtype.ext ((val (p _).2).trans k), sub_eq_zero] using l M (.sub (.var (.inl (index (j i a)))) (.var (.inr (index (j i a)))))
  choose f fix const law using point
  obtain ⟨U, late⟩ := Ultrafilter.exists_le (atTop : Filter (Finset (Σ i, E i)))
  have mem (x : Σ i, E i) : ∀ᶠ s : Finset _ in U, x ∈ s := .filter_mono late ((eventually_ge_atTop {x}).mono (by simp))
  refine ⟨_, inferInstance, Grand.Variety.Power.diag U, fun i => ?_⟩
  have lim x t z := tendsto_nhds_of_eventually_eq ((eventually_all.2 fun n : Fin 3 => mem ⟨i, x n⟩).mono fun s m => law i s x t m z)
  obtain ⟨φ, rep⟩ := Grand.Variety.exists_hom (U := U) (f := f i) (fun x => (Nominal.lies x).of fun g e => funext fun s => fix i s g x e) (lim 1 (.sub (.var 0) .one) (by simp))
    (fun a b => by simpa [sub_sub] using lim ![a + b, a, b] (.sub (.sub (.var 0) (.var 1)) (.var 2)) (by simp))
    (fun a b => lim ![a * b, a, b] (.sub (.var 0) (.mul (.var 1) (.var 2))) (by simp)) fun g a => lim ![g • a, a, a] (.sub (.var 0) (.smul g (.var 1))) (by simp)
  exact ⟨φ, fun a => ((rep _).eq_iff (.const a)).2 (tendsto_nhds_of_eventually_eq ((mem _).mono fun s m => sub_eq_zero.2 (const i s a m)))⟩

end FormsAsCovers.Summit.Prime
