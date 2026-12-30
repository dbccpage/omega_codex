import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.MaximumPrinciple
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.SlopesAndCrossings
import Gln.GaussianModel.RankTwo.Points.Grid.Action.Main
import Gln.GaussianModel.RankTwo.MainComponent.ConservationLaw.Basic

noncomputable section
namespace RankTwoForms.Integers.Dense
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Filter Topology Polynomial ValuedField
open Grid (LocalRingAtPrime Rep app)
open Grid.Action (remAt model)
open GaussianFoundations.Motives (Qbar)
open scoped Classical

section
variable {R : Type} [CommRing R] [Nontrivial R] {Q k : ℕ} {m f : R[X]} {u : Fin Q → R}

variable (Q m f) in
def mulMod : Module.End R (Fin Q → R) := toFn Q ∘ₗ modByMonicHom m ∘ₗ .mulLeft R f ∘ₗ ofFn Q

theorem ofFn_mulMod (h : m.Monic) (l : m.natDegree ≤ Q) : ofFn Q (mulMod Q m f u) = f * ofFn Q u %ₘ m := by
  ext i
  rcases lt_or_ge i Q with o | o
  · simp [o, mulMod, toFn]
  · rw [ofFn_coeff_eq_zero_of_ge _ o, coeff_eq_zero_of_degree_lt ((degree_modByMonic_lt _ h).trans_le (degree_le_of_natDegree_le (l.trans o)))]

theorem mem_range_cut : u ∈ (remAt Q (X ^ k : R[X])).range ↔ (ofFn Q u).degree < k := by
  rw [LinearMap.IsIdempotentElem.mem_range_iff (Grid.Action.remAt_idem (monic_X_pow k)), ← (injective_ofFn Q).eq_iff,
    Grid.Action.ofFn_remAt (monic_X_pow k), modByMonic_eq_self_iff (monic_X_pow k), degree_X_pow]

end

open Component.JetRanks (toMap)

theorem onMap_toMap {K : Lin} [Tensor K] [ValuedField K] (f : Laurent.Op K) (x) : sub.onMap (toMap f) x = app f x :=
  (Grid.rel_sub_graph.1 (by rw [← Component.JetRanks.graph_toMap, Hom.map_graph]; exact Lin.Map.rel_graph.2 rfl)).symm

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W}

theorem Rows.toQbar_injective (p) : Function.Injective (LocalRingAtPrime.toQbar p) := (injective_iff_map_eq_zero _).2 fun x h => by
  obtain ⟨m, u, n, e⟩ := x.exists_fraction
  obtain rfl : m = 0 := intEmb_inj.1 (by simpa [h] using congrArg (LocalRingAtPrime.toQbar p) e.symm)
  exact (LocalRingAtPrime.isUnit_iff.2 (mt p.mem_ideal.2 n)).mul_left_eq_zero.1 (e.trans (map_zero _))

theorem isUnit_of_hasResidue {p : RayPrime} {x : LocalRingAtPrime p} {r} (h : HasResidue p (LocalRingAtPrime.toQbar p x) r) : IsUnit x ↔ r ≠ 0 := by
  obtain ⟨a, b, n, e, k⟩ := h
  have : x * algebraMap _ _ b = algebraMap _ _ a := Rows.toQbar_injective p (by simpa using e)
  simpa [← this, ← k, n, LocalRingAtPrime.isUnit_iff.2 n] using LocalRingAtPrime.isUnit_iff (p := p) (a := a)

theorem HasResidue.sub {p z w r s} (h : HasResidue p z r) (k : HasResidue p w s) : HasResidue p (z - w) (r - s) := by
  obtain ⟨⟨a, b, m, e, f⟩, c, d, n, e', f'⟩ := And.intro h k
  refine ⟨a * d - c * b, b * d, by simp [m, n], ?_, ?_⟩ <;> simp only [map_sub, map_mul, ← e, ← f, ← e', ← f'] <;> ring

namespace Slope
variable {x y : Slope F}

def num (x : Slope F) (i) : LocalRingAtPrime (F.p i) := Function.invFun (LocalRingAtPrime.toQbar _) (x.val i)

theorem toQbar_num (x : Slope F) : ∀ᶠ i in F.𝒰, LocalRingAtPrime.toQbar _ (x.num i) = x.val i := x.integral.mono fun i ⟨_, a, b, n, e, _⟩ => by
  obtain ⟨z, k⟩ := (LocalRingAtPrime.isUnit_iff.2 n).dvd (a := algebraMap _ _ a)
  exact Function.invFun_eq ⟨z, mul_right_cancel₀ (intEmb_ne (ne_zero_of_map n)) (by simpa [mul_comm, ← e] using congrArg (LocalRingAtPrime.toQbar _) k.symm)⟩

theorem isUnit_sub (x y : Slope F) : ∀ᶠ i in F.𝒰, IsUnit (x.num i - y.num i) ↔ x.res i ≠ y.res i := by
  filter_upwards [x.hasResidue, y.hasResidue, x.toQbar_num, y.toQbar_num] with i a b c d
  exact (isUnit_of_hasResidue (by simpa only [map_sub, c, d] using a.sub b)).trans sub_ne_zero

theorem Apart.isUnit (h : x.Apart y) : ∀ᶠ i in F.𝒰, IsUnit (x.num i - y.num i) := h.mp ((x.isUnit_sub y).mono fun _ => Iff.mpr)

end Slope

variable (F) (Λ : Levels W) (l : F.I → ℝ)

theorem zeros_num (n : ℕ) (x : Slope F) : Grid.zeros F Λ l (fun i => LocalRingAtPrime.toQbar _ (x.num i)) n = Grid.zeros F Λ l (fun i => x.val i) n := by
  have (c : F.I → Qbar) : HasLim fun i => (Λ.frame (l i)).kernel Unit 1 (c i) (n : ℝ)⁻¹ :=
    .of_on (S := Λ.sites) (countable_levels Λ) fun i => Λ.sites_frame (l i) ▸ Frame.on_kernel _
  exact F.limit.lim_congr (x.toQbar_num.mono fun i h => by simp only [h])

theorem exists_line {n : ℕ} (pos : 0 < n) : ∃ X : Line F.K (Slope F), X.sites = Λ.sites ∧ X.N = n ∧ X.ε = (n : ℝ)⁻¹ ∧ X.apart = Slope.Apart ∧
    X.P = (fun k : ℕ => Grid.polys F Λ l (k / n)) ∧ X.E = fun c => Grid.zeros F Λ l (fun i => c.val i) n := by
  let ψ := (model F Λ l).rep
  let d (k : ℕ) (j : F.I × τ) := (Λ.width (l j.1)).len (k / n) j.2
  let m (c : Slope F) (j : F.I × τ) := (X - C (c.num j.1)) ^ d 1 j
  let P (k j) := (remAt (Λ.width (l j.1) j.2) (X ^ d k j : (LocalRingAtPrime (F.p j.1))[X])).range
  let E (c j) := (remAt (Λ.width (l j.1) j.2) (m c j)).ker
  let f (c j) := mulMod (Λ.width (l j.1) j.2) (X ^ Λ.width (l j.1) j.2) (m c j)
  have mon (c j) : (m c j).Monic := (monic_X_sub_C _).pow _
  have le {k} (h : k ≤ n) (j) : d k j ≤ Λ.width (l j.1) j.2 :=
    Nat.floor_le_of_le (mul_le_of_le_one_left (by simp) (div_le_one_of_le₀ (mod_cast h) (by simp)))
  have add (k j) : d 1 j + d k j ≤ d (k + 1) j := Nat.le_floor <| by
    push_cast; simp only [d, Width.len]; grw [Nat.floor_le (by positivity), Nat.floor_le (by positivity)]; push_cast; ring_nf; rfl
  have hP (k : ℕ) : Grid.polys F Λ l (k / n) = ψ.space (P k) := by
    simp [← Grid.Action.polys_model F Λ l (v := k / n) (by positivity), P, Grid.Action.remAt_X_pow, Rep.polys, ψ, d, Width.len]
  have hE (c : Slope F) : Grid.zeros F Λ l (fun i => c.val i) n = ψ.space (E c) := by
    rw [← zeros_num]
    refine .trans (congrArg F.limit.lim (_root_.funext fun i => ?_)) (Grid.Action.space_remAt F Λ l c.num (ε := (1 : ℕ) / n) (by positivity)).2.symm
    rw [Acts.kernel_eq _ (.adm _) (by positivity), Acts.multiples, Acts.polys_eq_top _ (by simp), top_inf_eq, Nat.cast_one, one_div]
  have mE {c j u} : u ∈ E c j ↔ m c j ∣ ofFn _ u := Grid.Action.remAt_eq_zero (mon c j)
  have mul {k c j u} (h : k < n) (i : u ∈ P k j) : ofFn _ (f c j u) = m c j * ofFn _ u ∧ f c j u ∈ P (k + 1) j := by
    have a : (m c j * ofFn _ u).degree < d (k + 1) j := by
      grw [← add k j]; rw [degree_mul, Nat.cast_add]
      simpa [m] using WithBot.add_lt_add_left (x := (d 1 j : WithBot ℕ)) (by simp) (mem_range_cut.1 i)
    have e : ofFn _ (f c j u) = m c j * ofFn _ u := (ofFn_mulMod (monic_X_pow _) (by simp)).trans
      ((modByMonic_eq_self_iff (monic_X_pow _)).2 (a.trans_le (by simpa using le h j)))
    exact ⟨e, mem_range_cut.2 (e ▸ a)⟩
  have maps {U V} (a) (h : ∀ᶠ j in (Grid.base F).𝒱, ∀ u ∈ U j, a j u ∈ V j) {x} (i : x ∈ sub (ψ.space U)) : app (ψ.hom a) x ∈ sub (ψ.space V) :=
    Grid.opImage_le_iff.1 (ψ.image_space (h.mono fun _ h => Submodule.map_le_iff_le_comap.2 h)) x i
  have key {k b Z x} (a a') (g : ∀ j : F.I × τ, (LocalRingAtPrime (F.p j.1))[X]) (z : Lies Λ.sitesᶜ Z) (h : ∀ᶠ j in (Grid.base F).𝒱, ∀ u ∈ P k j, m b j ∣ ofFn _ (a' j u) - g j * ofFn _ (a j u))
      (i : x ∈ sub (ψ.space (P k))) (v : app (ψ.hom a) x ∈ Z ⊔ sub (ψ.space (E b))) : app (ψ.hom a') x ∈ Z ⊔ sub (ψ.space (E b)) := by
    let r (j) := mulMod (Λ.width (l j.1) j.2) (m b j) (g j)
    have e (j u) : m b j ∣ g j * ofFn _ u - ofFn _ (r j u) := by
      rw [ofFn_mulMod (mon b j) (by simpa [m] using le pos j), modByMonic_eq_sub_mul_div]; simp
    have s := maps (V := E b) (a' - r * a) (h.mono fun j h u i => mE.2 (by simpa using (h u i).add (e j (a j u)))) i
    obtain ⟨y, p, w, q, t⟩ := Lin.Sub.mem_sup.1 v
    refine Lin.Sub.mem_sup.2 ⟨_, Grid.opImage_le_iff.1 (ψ.stable r z) y p, _, add_mem s (maps (V := E b) r (.of_forall fun j u i => ?_) q), ?_⟩
    · exact mE.2 ((dvd_sub_right ((mE.1 i).mul_left _)).1 (e j u))
    · simp only [map_sub, map_mul, LinearMap.sub_apply, Module.End.mul_apply, ← t, map_add]; abel
  have top (x) : x ∈ sub (ψ.space fun _ => ⊤) := by simp [Rep.space]
  refine ⟨⟨Λ.sites, n, _, _, _, Slope.Apart, fun c => sub.onMap (toMap (ψ.hom (f c))), by positivity, ?_, fun _ => Grid.on_polys .., fun _ => Grid.on_zeros ..,
    fun c => ?_, fun c x i => ?_, fun c Z z x i => ?_, fun c k h x i => ?_, fun a b k Z h z x i => ?_, fun {a b k Z} o h z x i => ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro a b h; simp only [hP]
    exact ψ.space_mono (.of_forall fun j u i => mem_range_cut.2 ((mem_range_cut.1 i).trans_le (by simp only [d, Width.len]; gcongr)))
  · have : HasLim fun i => (Λ.frame (l i)).kernel Unit 1 (c.val i) (n : ℝ)⁻¹ := .of_on (S := Λ.sites) (countable_levels Λ) fun i => Λ.sites_frame (l i) ▸ Frame.on_kernel _
    exact F.limit.rk_lim_eq (tendsto_const_nhds.congr fun i => (Acts.rk_kernel _ (.adm _) (by positivity) (Nat.cast_inv_le_one n) (by simp)).symm)
  · simp only [hP, hE]
    let r (j) := remAt (Λ.width (l j.1) j.2) (m c j)
    refine Lin.Sub.mem_sup.2 ⟨_, ⟨maps r (.of_forall fun j u _ => mem_range_cut.2 ?_) (top x), Grid.opImage_le_iff.1 (ψ.integral r) x i⟩,
      _, maps (1 - r) (.of_forall fun j u _ => mE.2 ?_) (top x), by simp⟩
    · rw [Grid.Action.ofFn_remAt (mon c j)]; simpa [m] using degree_modByMonic_lt (ofFn _ u) (mon c j)
    · simp [r, Grid.Action.ofFn_remAt (mon c j), modByMonic_eq_sub_mul_div]
  all_goals simp only [hP, hE, Lin.Sub.mem_inf, Lin.Map.mem_preimage, onMap_toMap, Hom.map_inf] at i ⊢
  · exact Grid.opImage_le_iff.1 (ψ.stable _ z) x i
  · exact ⟨maps _ (.of_forall fun j u i => (mul h i).2) i, maps _ (.of_forall fun j u i => mE.2 ⟨_, (mul h i).1⟩) i⟩
  · exact key 1 (f a) (m a) z (.of_forall fun j u i => by simp [(mul h i).1]) i.1 (by simpa using i.2)
  · have : ∀ᶠ j in (Grid.base F).𝒱, IsCoprime (m a j) (m b j) := o.isUnit.mono fun i u => univ_mem' (f := (τ.𝒰 : Filter τ)) fun _ =>
      (isCoprime_X_sub_C_of_isUnit_sub u).pow
    obtain ⟨g, e⟩ := skolem.1 this
    simpa using key (f a) 1 g z (e.mono fun j ⟨t, e⟩ u i => ⟨t * ofFn _ u, by simp [(mul h i).1]; linear_combination -ofFn _ u * e⟩) i.1 i.2

end RankTwoForms.Integers.Dense
