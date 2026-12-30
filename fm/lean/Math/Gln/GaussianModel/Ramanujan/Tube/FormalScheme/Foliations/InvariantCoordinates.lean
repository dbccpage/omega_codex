import Gln.GaussianModel.Ramanujan.Tube.FormalScheme.Foliations.PowerExtension
import Gln.GaussianModel.Ramanujan.Tube.FormalScheme.Foliations.AdjoinRoots

set_option backward.isDefEq.respectTransparency false

namespace RamanujanBound.Tube.Leaves
open Roots
variable {k R S T : Type} [Field k] {e d Q : ℕ} {ℒ : Leaves k e d} [CommRing R] [Algebra k R]
  [CommRing S] [Algebra k S] [Algebra.FiniteType k S] [CommRing T] [Algebra k T] [Algebra.FiniteType k T]
  {a : ℒ.Fn →ₐ[k] S} {c c' : Fin e → S} {b : ℒ.Fn →ₐ[k] Roots Q c} {b' : ℒ.Fn →ₐ[k] Roots Q c'} {f g : ℒ.Fn}

structure Over (a : ℒ.Fn →ₐ[k] S) (b : ℒ.Fn →ₐ[k] Roots Q c) : Prop where
  near : ℒ.Near ((IsScalarTower.toAlgHom k S _).comp a) b
  y (i) : b (ℒ.y i) = Y Q c i

theorem Over.unique {b' : ℒ.Fn →ₐ[k] Roots Q c} (h : Over a b) (h' : Over a b') : b = b' :=
  (h.near.symm.trans h'.near).unique fun i => by rw [h.y, h'.y]

theorem Over.map (h : Over a b) {g : S →ₐ[k] T} {a' c'} (r : ℒ.Near (g.comp a) a') (E) : Over a' ((Roots.map g c' E).comp b) := by
  refine ⟨(r.symm.map _).trans ?_, by simp [h.y]⟩
  convert h.near.map (Roots.map g c' E) using 1
  exact AlgHom.ext (by simp)

theorem isNilpotent_sub (p : ℕ) [Fact p.Prime] [CharDvd S p] {n : ℕ} {x y : S} : IsNilpotent (x ^ p ^ n - y ^ p ^ n) ↔ IsNilpotent (x - y) := by
  rw [← frob_apply S, ← frob_apply S, ← map_sub]
  exact ⟨.of_pow, (·.map _)⟩

noncomputable def Fn.ideal (a : ℒ.Fn →ₐ[k] S) : Ideal S := ℒ.I.map (a.comp ℒ.of)

theorem Extends.sub_mem [Algebra S T] [IsScalarTower k S T] (H : ℒ.Extends f g) {b} (r : ℒ.Near ((IsScalarTower.toAlgHom k S T).comp a) b)
    (l : T →ₗ[S] S) {K : Ideal S} (h : ∀ x, l x ∈ K) : l (b g) - l (algebraMap S T (a f)) ∈ Fn.ideal a * K := by
  have := Ideal.Quotient.eq.1 <| H _ _ _ (r.map (Ideal.Quotient.mkₐ k ((Fn.ideal a).map (algebraMap S T))))
    fun f m => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem (a.comp ℒ.of) m))
  rw [← map_sub]
  refine (Submodule.smul_le (P := Submodule.comap l (Fn.ideal a * K))).2 (fun s m x _ => ?_) ((Ideal.smul_top_eq_map _).ge this)
  simpa using Ideal.mul_mem_mul m (h x)

variable (p : ℕ) [hp : Fact p.Prime] [CharP k p] {n : ℕ}

theorem Near.exists_over (h : ℒ.Near a a) (nil : ∀ i, IsNilpotent (c i - a (ℒ.y i) ^ p ^ n)) : ∃ b : _ →ₐ[k] Roots (p ^ n) c, Over a b := by
  have := CharDvd.map p (algebraMap k (Roots (p ^ n) c))
  refine ((h.map _).move fun i => (isNilpotent_sub p (n := n)).1 ?_).imp fun _ h => ⟨h.1, h.2⟩
  simpa using (nil i).map (algebraMap S (Roots (p ^ n) c))

include p in
theorem Extends.contract [NeZero Q] (H : ℒ.Extends f g) (r : ℒ.Near a a) (h : Over a b) (h' : Over a b') {K : Ideal S} (m : ∀ i, c i - c' i ∈ K) :
    (basis Q c).repr (b g) 0 - (basis Q c').repr (b' g) 0 ∈ Fn.ideal a * K := by
  have {c} {b : _ →ₐ[k] Roots Q c} (h : Over a b) : ∀ᶠ n : ℕ in .atTop, ∀ i, Y Q c i ^ p ^ n = Algebra.ofId S _ (a (ℒ.y i) ^ p ^ n) := by
    refine Filter.eventually_all.2 fun i => ?_
    have := CharDvd.map p (algebraMap k (Roots Q c))
    obtain ⟨N, z⟩ := h.near.symm.nil (ℒ.y i)
    filter_upwards [Filter.eventually_ge_atTop N] with n l
    have := pow_eq_zero_of_le (l.trans (Nat.lt_pow_self hp.out.one_lt).le) z
    rw [← frob_apply, map_sub, sub_eq_zero, h.y] at this
    simpa using this
  obtain ⟨n, u, u'⟩ := ((this h).and (this h')).exists
  obtain ⟨w, o⟩ := r.exists_over p (n := n) (c := fun i => a (ℒ.y i) ^ p ^ n) (by simp)
  have E {c} {b : _ →ₐ[k] Roots Q c} (h : Over a b) (u) : Roots.lift (Algebra.ofId S _) (Y Q c) u (w g) = b g := by
    refine AlgHom.congr_fun (Over.unique (b := ((Roots.lift _ _ u).restrictScalars k).comp w) ⟨?_, by simp [o.y]⟩ h) g
    convert o.near.map ((Roots.lift _ _ u).restrictScalars k) using 1
    exact AlgHom.ext (by simp)
  have := H.sub_mem o.near ((basis Q c).coord 0 ∘ₗ (Roots.lift _ _ u).toLinearMap - (basis Q c').coord 0 ∘ₗ (Roots.lift _ _ u').toLinearMap) (K := K) ?_
  · simpa [E h, E h'] using this
  intro x
  have : Roots.map (Ideal.Quotient.mkₐ S K) (fun i => Ideal.Quotient.mkₐ S K (c' i)) (fun i => Ideal.Quotient.eq.2 (m i)) (Roots.lift _ _ u x) =
      Roots.map (Ideal.Quotient.mkₐ S K) _ (fun _ => rfl) (Roots.lift _ _ u' x) := by
    induction x using Roots.ind with
    | const s => simp only [AlgHom.commutes]
    | add x y e f => simp only [map_add, e, f]
    | mul x i e => simp only [map_mul, e, lift_Y, map_Y]
  have := congrArg ((basis ..).repr · 0) this
  simp only [repr_map] at this
  exact Ideal.Quotient.eq.1 this

theorem Near.fixed (r : ℒ.Near a a) {g : Fin e → ℒ.Fn} (H : ∀ i, ℒ.Extends (ℒ.y i ^ p ^ n) (g i)) :
    ∃! c, ∃ b : _ →ₐ[k] Roots (p ^ n) c, Over a b ∧ ∀ i, (basis _ c).repr (b (g i)) 0 = c i := by
  obtain ⟨N, z⟩ := CompletedPolynomialRing.exists_kill (a.comp ℒ.of).toRingHom (near_self.1 r)
  have z : Fn.ideal a ^ N ≤ ⊥ := (Ideal.map_pow ..).symm.trans_le (Ideal.map_le_iff_le_comap.2 z)
  have (N : ℕ) : ∃ (c : _) (b : _ →ₐ[k] Roots (p ^ n) c), Over a b ∧ ∀ i, (basis _ c).repr (b (g i)) 0 - c i ∈ Fn.ideal a ^ N := by
    induction N with
    | zero => exact ⟨fun i => a (ℒ.y i) ^ p ^ n, (r.exists_over p (by simp)).imp fun b o => ⟨o, by simp⟩⟩
    | succ M h =>
      obtain ⟨c, b, o, m⟩ := h
      refine ⟨fun i => (basis _ c).repr (b (g i)) 0, (r.exists_over p fun i => ⟨N, z (Ideal.pow_mem_pow ?_ N)⟩).imp fun b' o' =>
        ⟨o', fun i => (pow_succ' (Fn.ideal a) M).ge ((H i).contract p r o' o m)⟩⟩
      have := (H i).sub_mem o.near ((basis _ c).coord 0) (K := ⊤) fun _ => trivial
      simpa only [Module.Basis.coord_apply, repr_algebraMap, Finsupp.single_eq_same, Ideal.mul_top, ← map_pow] using this
  obtain ⟨c, b, o, m⟩ := this N
  have E (i) := sub_eq_zero.1 (z (m i))
  refine ⟨c, ⟨b, o, E⟩, fun c' ⟨b', o', E'⟩ => ?_⟩
  have (N : ℕ) : ∀ i, c' i - c i ∈ Fn.ideal a ^ N := by
    induction N with
    | zero => simp
    | succ N h => exact fun i => by simpa only [E, E', pow_succ'] using (H i).contract p r o' o h
  exact funext fun i => sub_eq_zero.1 (z (this N i))

theorem Invariants.exists_near (ℛ : ℒ.Invariants R) : ∃ (n : ℕ) (ρ : Fin e → R), ∀ (S : Type) [CommRing S] [Algebra k S] [Algebra.FiniteType k S]
    (a : _ →ₐ[k] S), ℒ.Near a a → ∀ i, IsNilpotent (a (ℛ.incl (ρ i)) - a (ℒ.y i) ^ p ^ n) := by
  obtain ⟨n, H⟩ := (Filter.eventually_all.2 fun i => exists_extends p (ℒ.y i)).exists
  choose g H using H
  obtain ⟨ρ, h⟩ := ℛ.implicit (fun S _ _ _ a c => ∃ b : _ →ₐ[k] Roots (p ^ n) c, Over a b ∧ ∀ i, (basis _ c).repr (b (g i)) 0 = c i)
    (fun S _ _ _ a r => r.fixed p H) fun S T _ _ _ _ _ _ g a a' c r ⟨b, o, E⟩ => ⟨_, o.map r fun _ => rfl, by simp [E]⟩
  refine ⟨n, ρ, fun S _ _ _ a r i => ?_⟩
  obtain ⟨b, o, -⟩ := h S a r
  have := Ideal.mem_of_dvd (nilradical _) (sub_dvd_pow_sub_pow _ _ (p ^ n)) (o.near.symm.nil (ℒ.y i))
  exact (IsNilpotent.map_iff (Roots.injective (Q := p ^ n) (c := fun i => a (ℛ.incl (ρ i))))).1 (by simpa [o.y, mem_nilradical] using this)

end RamanujanBound.Tube.Leaves
