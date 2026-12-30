import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Matrices.MatrixPencils
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Constants.UncountableExchange
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.SecondLift.Main

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.Lift

open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Variety Filter Topology Matrix
open QuaternionForms (Mx.img Mx.rk)
open Grand.Lift (Carrier)

theorem exists_skolem {K J : Type} [Nonempty K] [Countable J] {α : J → Type} [∀ j, Finite (α j)] (R : ∀ j, Set (α j → K)) : ∃ M : Set K, M.Countable ∧
    ∀ (s : Finset K) (t : Finset J), ∃ φ : K → K, (∀ x, φ x ∈ M) ∧ ∀ j ∈ t, ∀ v ∈ R j, (∀ i, v i ∈ s) → φ ∘ v ∈ R j := by
  choose! w spec using fun (p : Finset (Σ j, α j → ℕ)) (k : ∃ w : ℕ → K, ∀ q ∈ p, w ∘ q.2 ∈ R q.1) => k
  refine ⟨_, Set.countable_range w.uncurry, fun s t => ?_⟩
  obtain ⟨e, all⟩ := Set.countable_iff_exists_subset_range.1 s.countable_toSet
  have fin := (t.finite_toSet.biUnion fun j _ => ((Set.Finite.pi' fun _ : α j => s.finite_toSet).inter_of_right (R j)).image fun v => (⟨j, e.invFun ∘ v⟩ : Σ j, α j → ℕ))
  refine ⟨w fin.toFinset ∘ e.invFun, fun _ => ⟨(_, _), rfl⟩, fun j m v r l => spec fin.toFinset ⟨e, fun _ m => ?_⟩ ⟨j, e.invFun ∘ v⟩ (fin.mem_toFinset.2 (Set.mem_biUnion m ⟨v, ⟨r, l⟩, rfl⟩))⟩
  obtain ⟨j, -, v, ⟨r, l⟩, rfl⟩ := Set.mem_iUnion₂.1 (fin.mem_toFinset.1 m)
  exact Set.mem_of_eq_of_mem (funext fun i => Function.invFun_eq (all (l i))) r

variable {σ K L R : Type} [OpField K] [OpField L]

variable (K) in
set_option maxHeartbeats 800000 in
theorem exists_coheir : ∃ (L : Type) (_ : OpField L) (j : K →ₒ L), ∀ {M : Set K} {J : Type} [Countable J] {α β : J → Type} [∀ j, Fintype (α j)] [∀ j, Fintype (β j)]
    (u : ∀ j, σ → Matrix (α j) (α j) K) (v : ∀ j, σ → Matrix (β j) (β j) K), M.Countable → 1 ∈ M → ∃ (Θ : K →+* L) (S : Set σ), S.Countable ∧ (∀ x ∈ M, Θ x = j x) ∧ (∀ x, Θ (od x) = od (Θ x)) ∧
      ∀ i (x : Matrix (β i) (α i) K), (∀ s ∈ S, x * u i s = v i s * x) → ∀ s, x.map j * (u i s).map Θ = (v i s).map Θ * x.map j := by
  classical
  let U : Ultrafilter (Finset K × ℕ) := .of atTop
  have le : U.toFilter ≤ atTop := Ultrafilter.of_le _
  have : GaussianFoundations.Unbounded (U : Filter (Finset K × ℕ)) := ⟨Prod.snd, tendsto_atTop.2 fun n => le ((eventually_ge_atTop (∅, n)).mono fun _ l => l.2)⟩
  refine ⟨Power K U, inferInstance, Power.diag U, fun {M J} _ α β _ _ u v few one => ?_⟩
  have := few.to_subtype
  let pair (j s) := Sum.elim (Function.uncurry (u j s)) (Function.uncurry (v j s))
  let arity : J ⊕ Option M → Type := Sum.elim (fun i => Sum (α i × α i) (β i × β i)) fun _ => Fin 5
  have fin (j) : Finite (arity j) := by cases j <;> dsimp [arity] <;> infer_instance
  let R : ∀ j, Set (arity j → K) := Sum.rec (fun j => .range (pair j)) (Option.rec (.range fun x : K × K => ![x.1, x.2, x.1 + x.2, x.1 * x.2, od x.1]) fun x => {![x.1, 1, 1, 1, 1]})
  obtain ⟨N, small, each⟩ := exists_skolem R
  obtain ⟨e, onto⟩ := exists_surjective_nat (J ⊕ Option M)
  choose φ mem keeps using fun i : Finset K × ℕ => each i.1 ((Finset.Iic i.2).image e)
  replace keeps (j) {w} (r : w ∈ R j) : ∀ᶠ i in U, φ i ∘ w ∈ R j := let ⟨n, k⟩ := onto j
    le ((eventually_ge_atTop ((Set.finite_range w).toFinset, n)).mono fun i l => keeps i j (Finset.mem_image.2 ⟨n, Finset.mem_Iic.2 l.2, k⟩) w r fun _ => l.1 (by simp))
  have := small.to_subtype
  obtain ⟨S, -, count, lies⟩ := (Nominal.lies (Subtype.val : N → K)).exists_countable
  replace lies (i x) : Lies S (φ i x) := lies.apply ⟨_, mem i x⟩
  choose Θ rep using fun x => show ∃ w : Power K U, Rep (φ · x) w from ⟨_, ⟨S, Set.subset_univ _, count, fun _ q => funext fun i => (lies i x).fixed q⟩, rfl⟩
  have eq {a b} {x y : Power K U} (p : Rep a x) (q : Rep b y) (e : ∀ᶠ i in U, a i = b i) : x = y := (p.eq_iff q).2 (tendsto_const_nhds.congr' (e.mono fun _ e => (sub_eq_zero.2 e).symm))
  have const (x : K) : Rep (fun _ => x) (Power.diag U x) := .const x
  have laws (x y) : ∀ᶠ i in U, φ i (x + y) = φ i x + φ i y ∧ φ i (x * y) = φ i x * φ i y ∧ φ i (od x) = od (φ i x) := (keeps (.inr none) ⟨(x, y), rfl⟩).mono fun i ⟨⟨a, b⟩, e⟩ => by
    replace e (n : Fin 5) := congrFun e n
    obtain rfl : a = φ i x := e 0
    obtain rfl : b = φ i y := e 1
    exact ⟨(e 2).symm, (e 3).symm, (e 4).symm⟩
  have fix (x) (m : x ∈ M) : Θ x = Power.diag U x := eq (rep x) (const x) ((keeps (.inr (some ⟨x, m⟩)) rfl).mono fun _ e => congrFun (Set.mem_singleton_iff.1 e) (0 : Fin 5))
  choose pick val using fun j (w : {w : _ → N // Subtype.val ∘ w ∈ Set.range (pair j)}) => w.2
  refine ⟨.mk' ⟨⟨Θ, (fix 1 one).trans (map_one _)⟩, fun x y => eq (rep _) ((rep x).mul (rep y)) ((laws x y).mono fun _ => (·.2.1))⟩
    fun x y => eq (rep _) ((rep x).add (rep y)) ((laws x y).mono fun _ => (·.1)), _, Set.countable_iUnion (Set.countable_range <| pick ·), fix, fun x => ?_, fun j x comm s => ?_⟩
  · obtain ⟨g, e⟩ := Site.exists_extend count (f := TestsBoundedBy.odd) TestsBoundedBy.odd.injective.injOn
    have same {K : Type} [OpField K] {x : K} (l : Lies S x) : od x = g • x := QuaternionForms.move_eq _ l e
    exact (eq (rep _) ((rep x).smul g) ((laws x x).mono fun i k => k.2.2.trans (same (lies i x)))).trans
      (same ⟨S, le_rfl, count, fun p q => eq ((rep x).smul p) (rep x) (.of_forall fun i => (lies i x).fixed q)⟩).symm
  have sum {γ : Type} (t : Finset γ) {a : γ → _ → K} {x : γ → Power K U} (r : ∀ k, Rep (a k) (x k)) : Rep (∑ k ∈ t, a k ·) (∑ k ∈ t, x k) := by
    induction t using Finset.cons_induction with
    | empty => simpa using const 0
    | cons k t _ ih => simp only [Finset.sum_cons]; exact (r k).add ih
  refine Matrix.ext fun a b => eq (sum _ fun k => (const (x a k)).mul (rep (u j s k b))) (sum _ fun k => (rep (v j s a k)).mul (const (x k b))) ((keeps (.inl j) ⟨s, rfl⟩).mono fun i m => ?_)
  have e := val j ⟨fun k => ⟨_, mem i (pair j s k)⟩, m⟩
  have key := comm _ (Set.mem_iUnion.2 ⟨j, ⟨fun k => ⟨_, mem i (pair j s k)⟩, m⟩, rfl⟩)
  generalize pick j _ = t at e key
  rw [show u j t = (u j s).map (φ i) from Matrix.ext fun a b => congrFun e (.inl (a, b)), show v j t = (v j s).map (φ i) from Matrix.ext fun a b => congrFun e (.inr (a, b))] at key
  exact congrFun₂ key a b

theorem Measure.corank_map [Algebra ℚ K] [Algebra ℚ L] [Ring R] [Algebra ℚ R] [RamanujanBound.BigLength R] (μ : Measure σ) (V : Carrier L R) (f : K →+* L) {ι γ : Type} [Fintype ι] [Fintype γ]
    {ω : σ → Matrix ι ι K} {y : Matrix ι γ K} (k : (matrices ω).Keeps (Mx.img y)) : (matrices fun s => (ω s).map f).Keeps (Mx.img (y.map f)) ∧
      corank (μ.via V) (matrices fun s => (ω s).map f) (Mx.img (y.map f)) = corank (μ.via ⟨V.V, V.φ.comp f, V.fin⟩) (matrices ω) (Mx.img y) := by
  classical
  obtain ⟨g, reg, -⟩ := QuaternionForms.Mx.regular y
  have same : Mx.img y = Mx.img (y * g) := (QuaternionForms.Mx.img_le_img.2 ⟨y, reg.symm⟩).antisymm (QuaternionForms.Mx.img_mul_le ..)
  rw [(img_map_le f same.le).antisymm (img_map_le f same.ge)]
  rw [same] at k ⊢
  generalize y * g = y at k
  have l : (matrices fun s => (ω s).map f).Keeps (Mx.img (y.map f)) := fun s => Submodule.map_le_iff_le_comap.1 ((QuaternionForms.Mx.img_mul ..).ge.trans
    ((congrArg Mx.img Matrix.map_mul).ge.trans (img_map_le f ((QuaternionForms.Mx.img_mul (ω s) y).trans_le (Submodule.map_le_iff_le_comap.2 (k s))))))
  rw [k.corank, l.corank, ← μ.value_eq V (ω := fun s => (ω s).map f) (y := y.map f) (X := l.quot) (Submodule.mkQ _) (Submodule.mkQ_surjective _) (fun _ _ => rfl) fun _ => Submodule.Quotient.mk_eq_zero _]
  exact ⟨l, μ.value_eq ⟨V.V, V.φ.comp f, V.fin⟩ (ω := ω) (y := y) (X := k.quot) (Submodule.mkQ _) (Submodule.mkQ_surjective _) (fun _ _ => rfl) fun _ => Submodule.Quotient.mk_eq_zero _⟩

variable (K) in
set_option maxHeartbeats 800000 in
theorem Measure.exists_sparse [Algebra ℚ K] (μ : Measure σ) : ∃ C : Summit.Near.Copy K, ∀ {M : Set K} {J : Type} [Countable J] {α : J → Type} [∀ j, Fintype (α j)]
    (ω : ∀ j, σ → Matrix (α j) (α j) K), M.Countable → ∃ (R : Type) (_ : Ring R) (_ : Algebra ℚ R) (_ : RamanujanBound.BigLength R) (V : Carrier K R) (T : K →+* C.L) (N : Kernels (μ.via V) T) (S : Set σ),
      S.Countable ∧ 0 < (RamanujanBound.moduleLength R V.V).toReal ∧ (∀ j a b, Lies (.range TestsBoundedBy.odd) (N.Z (ω j) a b)) ∧ (∀ x ∈ M, T x = C.T x) ∧
        ∀ i j (x : Matrix (α j) (α i) K), (∀ s ∈ S, x * (ω i s).map od = (ω j s).map od * x) → Mx.img (x.map C.T * N.Z (ω i)) ≤ Mx.img (N.Z (ω j)) := by
  classical
  obtain ⟨L, _, j, all⟩ := exists_coheir (σ := σ) K
  let _ : Algebra ℚ L := (j.toRingHom.comp (algebraMap ℚ K)).toAlgebra' fun q x => by
    have unit := (Nat.cast_ne_zero.2 q.den_ne_zero).isUnit.map (j.toRingHom.comp (algebraMap ℚ K))
    generalize j.toRingHom.comp (algebraMap ℚ K) = f at unit
    have eq : f q * q.den = q.num := by rw [← map_natCast f, ← map_mul, q.mul_den_eq_num, map_intCast]
    exact unit.mul_right_cancel (by rw [map_natCast, mul_assoc x, eq, mul_assoc, ← Nat.cast_comm, ← mul_assoc, eq, Int.cast_comm])
  obtain ⟨C, R, _, _, _, V, N, pos, lies⟩ := μ.exists_kernels L
  refine ⟨⟨C.L, C.j.comp j, C.T.comp j.toRingHom, fun c => (congrArg C.T (QuaternionForms.map_move _ j j.map_smul' c)).trans (C.const _), fun l => C.lies (j.lies_iff.2 l)⟩, fun {M J} _ α _ ω few => ?_⟩
  obtain ⟨Θ, S, count, fix, odd, comm⟩ := all (fun (p : J × J) s => (ω p.1 s).map od) (fun p s => (ω p.2 s).map od) (few.insert 1) (.inl rfl)
  replace odd {α β : Type} (x : Matrix α β K) : (x.map Θ).map od = (x.map od).map Θ := Matrix.ext fun _ _ => (odd _).symm
  refine ⟨R, ‹_›, ‹_›, ‹_›, ⟨V.V, V.φ.comp Θ, V.fin⟩, C.T.comp Θ, ⟨fun ω => N.Z fun s => (ω s).map Θ, fun x e => N.natural (x.map Θ) fun s => by simp only [odd, ← Matrix.map_mul, e],
    fun {ι _} _ _ ω y k => ?_⟩, S, count, pos, fun _ => lies _ _, fun x m => congrArg C.T (fix x (.inr m)), fun a b x e => N.natural (x.map j) fun s => by simp only [odd, comm (a, b) x e]⟩
  have zero {K : Type} [OpField K] : Mx.img (0 : Matrix ι ι K) = ⊥ := LinearMap.range_eq_bot.2 (LinearMap.ext zero_mulVec)
  have base := (μ.corank_map V Θ (ω := ω) (y := (0 : Matrix ι ι K)) (zero (K := K) ▸ fun _ => bot_le)).2
  rw [Matrix.map_zero _ Θ.map_zero, zero, zero] at base
  rw [← base, ← (μ.corank_map V Θ k).2, ← N.rank _ (μ.corank_map V Θ k).1]
  exact congrArg (fun x => Mx.rk (fromCols (Matrix.map x C.T) _)) (odd y).symm

end FormsAsCovers.Summit.Prime.Lift
