import Gln.GaussianModel.Ramanujan.Sheaf.SectionsNearSet
import Gln.GaussianModel.Ramanujan.Variety.Lefschetz.WeakLefschetz
import Gln.GaussianModel.Ramanujan.Variety.Points.Topology

namespace RamanujanBound.Variety.Mod
open CategoryTheory Function Filter
noncomputable section

variable {k : Type} [Field k] {X : Variety k} {I : Ideal X.A} {M N Φ : X.Mod} {n n' : ℕ} {b : X.G} {z : X.Point}

variable (N I) in
def ofOrder (n : ℕ) : Submodule X.A N := ⨅ x ∈ X.zeros I, x.near (I ^ n • ⊤)

theorem mem_ofOrder {e : N} : e ∈ N.ofOrder I n ↔ ∀ x ∈ X.zeros I, e ∈ x.near (I ^ n • ⊤) := by simp only [ofOrder, Submodule.mem_iInf]

theorem map_near_smul {e : M} (h : e ∈ z.near (I • ⊤)) (u : M →ₗ[X.A] N) : u e ∈ z.near (I • ⊤) :=
  Point.map_near h u fun _ m => Point.le_near (Submodule.smul_top_le_comap_smul_top I u m)

theorem map_ofOrder {e : M} (h : e ∈ M.ofOrder I n) (u : M →ₗ[X.A] N) : u e ∈ N.ofOrder I n :=
  mem_ofOrder.2 fun x z => map_near_smul (mem_ofOrder.1 h x z) u

theorem ofOrder_anti (l : n ≤ n') : N.ofOrder I n' ≤ N.ofOrder I n :=
  iInf₂_mono fun _ _ => Point.near_mono (Submodule.smul_mono_left (Ideal.pow_le_pow_right l))

theorem ofOrder_of_smul {ι : Type} {s : ι → X.Form} {e : N} (av : X.Avoids (X.zeros I) s) (h : ∀ i, (s i).val • e ∈ N.ofOrder I n) : e ∈ N.ofOrder I n :=
  mem_ofOrder.2 fun x z => let ⟨i, n⟩ := av x z; Point.near_of_smul n (mem_ofOrder.1 (h i) x z)

theorem near_smul_iff {Z : Set X.Point} {f : M ⟶ N} (h : X.IsoOn Z f.hom) (hz : z ∈ Z) {m : M} : f m ∈ z.near (I • ⊤) ↔ m ∈ z.near (I • ⊤) := by
  refine ⟨fun e => ?_, (map_near_smul · _)⟩
  obtain ⟨s, n, m', p, e⟩ := Point.mem_near.1 (Point.near_le (T := .map f.hom (I • ⊤)) (Submodule.smul_le.2 fun a ha e _ => by
    obtain ⟨s, n, m, e⟩ := (surjOn_iff f).1 h.surj z hz e
    exact Point.mem_near.2 ⟨s, n, a • m, Submodule.smul_mem_smul ha trivial, by rw [map_smul, e, smul_comm]⟩) e)
  obtain ⟨t, n', e⟩ := (injOn_iff f).1 h.inj z hz (m' - s.val • m) (by simp [e])
  rw [smul_sub, sub_eq_zero] at e
  exact Point.near_of_smul n (Point.mem_near.2 ⟨t, n', e ▸ Submodule.smul_mem _ _ p⟩)

variable (N) in
def Detects (b : X.G) (z : X.Point) (n : ℕ) : Prop := ∀ e ∈ N.deg b, e ∈ z.near (z.ideal ^ n • ⊤) → e = 0

theorem Detects.mono (h : N.Detects b z n) (l : n ≤ n') : N.Detects b z n' :=
  fun e d m => h e d (Point.near_mono (Submodule.smul_mono_left (Ideal.pow_le_pow_right l)) m)

theorem Detects.eq_zero (h : N.Detects b z n) (hz : z ∈ X.zeros I) {e : N} (d : e ∈ N.deg b) (m : e ∈ N.ofOrder I n) : e = 0 :=
  h e d (Point.near_mono (Submodule.smul_mono_left (Ideal.pow_right_mono hz n)) (mem_ofOrder.1 m z hz))

variable (N I) in
def FractionsGlue (b : X.G) (n n' : ℕ) : Prop :=
  ∀ {ι : Type} [Finite ι] (t : ι → X.Form) (m : ι → N), X.Avoids (X.zeros I) t → (∀ i, m i ∈ N.deg ((t i).deg + b)) →
    (∀ i j, (t i).val • m j - (t j).val • m i ∈ N.ofOrder I n') → ∃ e ∈ N.deg b, ∀ i, (t i).val • e - m i ∈ N.ofOrder I n

variable [X.Projective] [X.Homog I] {φ : X.O ⟶ Φ}

section
variable (sat : X.SaturatedOn (X.zeros I) Φ) (iso : X.IsoOn (X.zeros I) φ.hom)

theorem saturated_thickening (M : X.Mod) (n : ℕ) : X.SaturatedOn (X.zeros I) ((M.modIdeal (I ^ n)).H 0) :=
  (saturated_H (M.modIdeal (I ^ n))).of_killed (I ^ n) (fun _ h => smul_H_eq_zero ((Submodule.Quotient.mk_surjective _).forall.2 fun _ =>
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.smul_mem_smul h trivial))) fun x => x.isPrime.le_of_pow_le

include sat iso

theorem exists_toFormal : ∃ ρ : Φ →ₗ[X.A] X.formal X.A I, (∀ m, ρ (φ m) = X.toFormal _ I m) ∧ (∀ {b e}, e ∈ Φ.deg b → ρ e ∈ X.O.formalDeg I b) ∧
    (∀ n e, (ρ e).1 n = 0 ↔ e ∈ Φ.ofOrder I n) ∧ Function.Injective ρ := by
  choose r hr using fun n => (saturated_thickening X.O n).exists_hom iso (X.O.toQuot _ ≫ (X.O.modIdeal (I ^ n)).toH)
  obtain ⟨ρ, e, d⟩ : ∃ ρ : Φ →ₗ[X.A] X.formal X.A I, (∀ m, ρ (φ m) = X.toFormal _ I m) ∧ ∀ {b e}, e ∈ Φ.deg b → ρ e ∈ X.O.formalDeg I b :=
    ⟨(LinearMap.pi fun n => (r n).hom).codRestrict _ fun e m n l => LinearMap.congr_fun
      ((saturated_thickening X.O m).hom_ext (u := X.mapH 0 (Submodule.factorPow I X.A l) ∘ₗ (r n).hom) (v := (r m).hom) iso.surj fun a =>
        (congrArg _ (hr n a)).trans ((mapH_toH ..).trans (hr m a).symm)) e, fun m => Subtype.ext (funext fun n => hr n m), fun d n => (r n).map_mem d⟩
  have k n (m : X.A) : (ρ (φ m)).1 n = 0 ↔ φ m ∈ Φ.ofOrder I n := by
    rw [e, toFormal_val, mem_ofOrder]
    refine ⟨fun h x _ => map_near_smul (M := X.O) (Lefschetz₂.toCohomology_mk_eq_zero_iff.1 h x) _, fun h => ?_⟩
    exact (Lefschetz₂.toCohomology_mk_eq_mk (m' := 0) fun x z => by rw [sub_zero]; exact (near_smul_iff iso z).1 (h x z)).trans (map_zero _)
  have onto := (surjOn_iff φ).1 iso.surj
  refine ⟨ρ, e, d, fun n p => ⟨fun h => mem_ofOrder.2 fun x z => ?_, fun h => (saturated_thickening X.O n).eq_zero fun x z => ?_⟩,
    (injective_iff_map_eq_zero _).2 fun p h => sat.eq_zero fun x z => ?_⟩ <;> obtain ⟨s, a, m, c⟩ := onto x z p
  · exact Point.near_of_smul a (c ▸ mem_ofOrder.1 ((k n m).1 (by rw [c]; simp [h])) x z)
  · exact ⟨s, a, by simpa [c] using (k n m).2 (c ▸ Submodule.smul_mem _ _ h)⟩
  · obtain ⟨t, a', c'⟩ := (toFormal_eq_zero (N := X.O) (m := m)).1 (by rw [← e, c, map_smul, h, smul_zero]) x z
    exact ⟨t * s, x.isPrime.mul_notMem a' a, by rw [Form.val_mul, mul_smul, ← c, ← map_smul, c', map_zero]⟩

variable (w : X.WeakLefschetz₃ I)
include w

theorem exists_poles (b : X.G) (hz : z ∈ X.zeros I) : ∃ s : X.Form, s.val ∉ z.ideal ∧ ∀ e ∈ Φ.deg b, ∃ m, φ m = s.val • e := by
  obtain ⟨ρ, c, d, -, i⟩ := exists_toFormal sat iso
  exact (w.out b z hz).imp fun s h => ⟨h.1, fun e m => (h.2 _ (d m)).imp fun m h => i (by rw [c, map_smul, h])⟩

theorem exists_detects [X.Integral] (b : X.G) (hz : z ∈ X.zeros I) : ∀ᶠ n in atTop, Φ.Detects b z n := by
  obtain ⟨ρ, c, d, -, i⟩ := exists_toFormal sat iso
  obtain ⟨n, h⟩ := w.exists_jet b hz
  refine eventually_atTop.2 ⟨n, fun _ => Detects.mono fun e m p => (map_eq_zero_iff _ i).1 ?_⟩
  obtain ⟨s, a, q, f⟩ := (surjOn_iff φ).1 iso.surj z hz e
  obtain ⟨t, a', p⟩ := Point.mem_near.1 ((near_smul_iff iso hz).1 (f ▸ Submodule.smul_mem _ s.val p))
  refine h _ (d m) (t.val * s.val) (z.isPrime.mul_notMem a' a) (t.val • q) (by simpa using p) ?_
  have : (t.val * s.val) • ρ e = X.toFormal _ I (t.val • q) := by rw [← c, map_smul, f, ← map_smul, mul_smul]
  exact congr(($this).1 n)

theorem exists_fractionsGlue (b : X.G) (n : ℕ) : ∀ᶠ n' in atTop, Φ.FractionsGlue I b n n' := by
  obtain ⟨ρ, c, d, k, i⟩ := exists_toFormal sat iso
  obtain ⟨n', l, h⟩ := exists_formal_lift I X.O b n
  refine eventually_atTop.2 ⟨n', fun _ l' ι _ t m av dm e => ?_⟩
  have S := saturated_thickening (I := I) X.O n'
  obtain ⟨u, hu⟩ := S.glue t (fun i => (ρ (m i)).1 n') av fun i j => by simpa [sub_eq_zero] using (k _ _).2 (ofOrder_anti l' (e i j))
  obtain ⟨F, dF, hF⟩ := h u (S.mem_deg fun x z => let ⟨i, a⟩ := av x z; ⟨_, a, hu i ▸ d (dm i) n'⟩)
  choose s a q hq using fun x : X.zeros I => (w.out b x x.2).imp fun _ h => And.intro h.1 (h.2 F dF)
  have av' : X.Avoids (X.zeros I) s := fun x z => ⟨⟨x, z⟩, a ⟨x, z⟩⟩
  obtain ⟨p, hp⟩ := sat.glue' s (fun x => φ (q x)) av' fun x y => i (by rw [ρ.map_smul, ρ.map_smul, c, c, ← hq, ← hq, smul_comm])
  have eF : (ρ p).1 n = F.1 n := (saturated_thickening X.O n).cancel av' fun x => by
    have : (s x).val • ρ p = (s x).val • F := by rw [← map_smul, hp, c, hq]
    exact congr(($this).1 n)
  have o i : (t i).val • p - m i ∈ Φ.ofOrder I n := (k _ _).1 <| by
    have := (congrArg (X.mapH 0 (Submodule.factorPow I X.A l)) (hu i)).trans ((ρ (m i)).2 n n' l)
    rw [map_smul, ← hF, ← eF] at this
    simpa [sub_eq_zero] using this
  refine ⟨Φ.proj b p, by simp, fun i => mem_ofOrder.2 fun x z => ?_⟩
  obtain ⟨s, a, h⟩ := Point.mem_near.1 (mem_ofOrder.1 (o i) x z)
  have := Φ.proj_mem_of_mem h (s.deg + ((t i).deg + b))
  rw [Φ.proj_add_smul s.mem, map_sub, Φ.proj_add_smul (t i).mem, Φ.proj_of_mem (dm i)] at this
  exact Point.mem_near.2 ⟨s, a, this⟩
end

variable (φ) in
def Framed (f : M ⟶ N) (a : X.G) (c : X.Form) : Prop :=
  ∃ (ι : Type) (u : ι → N →ₗ[X.A] Φ) (v : ι → Φ →ₗ[X.A] N), (∀ i, u i ∈ N.homDeg Φ (c.deg - a)) ∧ (∀ i, v i ∈ Φ.homDeg N a) ∧
    (∀ i, ∃ m ∈ M.deg a, ∀ x : X.A, v i (φ x) = x • f m) ∧ ∀ e, ∀ᶠ t : Finset ι in atTop, ∑ i ∈ t, v i (u i e) = c.val • e

theorem framed_of_split {Z : Set X.Point} (sat : X.SaturatedOn Z Φ) (iso : X.IsoOn Z φ.hom) (S : X.SaturatedOn Z N) {M' : X.Mod} {j : M' ⟶ M} {f : M ⟶ N}
    (h : X.IsoOn Z (j ≫ f).hom) {a : X.G} {c : X.Form} {ι : Type} (v : X.free (fun _ : ι => -a) ⟶ M) (u : M' ⟶ (X.free fun _ : ι => -a).twist c.deg)
    (e : ∀ m, v (u m) = c.val • j m) : Framed φ f a c := by
  classical
  choose u' hu using fun i => sat.exists_extend h (φ.hom ∘ₗ Finsupp.lapply i ∘ₗ u.hom)
  choose v' hv using fun i => S.exists_extend iso (LinearMap.toSpanSingleton X.A N (f (v (.single i 1))))
  have d i : v (.single i 1) ∈ M.deg a := v.map_mem <| (Submodule.mem_iInf _).2 fun l => by
    simp only [Submodule.mem_comap, Finsupp.lapply_apply, Finsupp.single_apply]; split_ifs <;> simp [X.one_mem]
  refine ⟨ι, u', v', fun i => sat.mem_homDeg h.surj fun g m hm => ?_, fun i => S.mem_homDeg iso.surj fun g x hx => ?_, fun i => ⟨_, d i, hv i⟩, fun p => ?_⟩
  · rw [hu]; exact φ.map_mem (X.O.mem_of_eq ((Submodule.mem_iInf _).1 (u.map_mem hm) i) ((add_assoc ..).trans (congrArg _ (sub_eq_add_neg ..).symm)))
  · rw [hv]; exact N.smul_mem hx (f.map_mem (d i))
  choose s n m hm using fun x : Z => (surjOn_iff _).1 h.surj x x.2 p
  obtain ⟨A, av⟩ := Avoids.exists_finset (s := s) fun x z => ⟨⟨x, z⟩, n ⟨x, z⟩⟩
  refine (eventually_all.2 fun x : A => eventually_ge_atTop (Finsupp.support (u (m x)))).mono fun t l => S.cancel av fun x => ?_
  have k : ∑ i ∈ t, (Finsupp.lapply (R := X.A) i (u (m x))) • Finsupp.single i (1 : X.A) = u (m x) := by
    simpa using (Finsupp.sum_of_support_subset _ (l x) _ (by simp)).symm.trans (Finsupp.sum_single _)
  rw [smul_comm _ c.val, ← hm, Finset.smul_sum]
  change _ = c.val • f (j (m x))
  rw [← map_smul, ← e, ← k, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_smul, ← map_smul, ← hm, hu, map_smul, map_smul]; exact hv ..

variable (sat : X.SaturatedOn (X.zeros I) Φ) (iso : X.IsoOn (X.zeros I) φ.hom) (w : X.WeakLefschetz₃ I) (a b : X.G)
include sat iso w

theorem framed_poles (hz : z ∈ X.zeros I) (c : X.Form) :
    ∃ s : X.Form, s.val ∉ z.ideal ∧ ∀ {M N : X.Mod} {f : M ⟶ N}, Framed φ f a c → ∀ e ∈ N.deg b, ∃ m, f m = (s * c).val • e := by
  refine (exists_poles sat iso w (b + (c.deg - a)) hz).imp fun s h => ⟨h.1, fun {M N f} ⟨ι, u, v, du, _, hv, sum⟩ e d => ?_⟩
  obtain ⟨t, p⟩ := (sum e).exists
  rw [Form.val_mul, mul_smul, ← p, Finset.smul_sum]
  refine sum_mem (S := f.hom.range) fun i _ => ?_
  obtain ⟨x, p⟩ := h.2 _ (du i _ _ d)
  obtain ⟨m, -, q⟩ := hv i
  exact ⟨x • m, by rw [map_smul, ← q, p, map_smul]⟩

variable [X.Integral] {κ : Type} [Finite κ] {c : κ → X.Form} (av : X.Avoids (X.zeros I) c)
include av

theorem framed_detects (hz : z ∈ X.zeros I) :
    ∀ᶠ n in atTop, ∀ {M N : X.Mod} {f : M ⟶ N}, X.SaturatedOn (X.zeros I) N → (∀ l, Framed φ f a (c l)) → N.Detects b z n := by
  refine (eventually_all.2 fun l => exists_detects sat iso w (b + ((c l).deg - a)) hz).mono fun n h M N f S F e d m => S.cancel av fun l => ?_
  obtain ⟨ι, u, v, du, -, -, sum⟩ := F l
  obtain ⟨t, p⟩ := (sum e).exists
  simp [← p, h l _ (du _ _ _ d) (map_near_smul m _)]

theorem framed_fractionsGlue (n : ℕ) :
    ∀ᶠ n' in atTop, ∀ {M N : X.Mod} {f : M ⟶ N}, X.SaturatedOn (X.zeros I) N → (∀ l, Framed φ f a (c l)) → N.FractionsGlue I b n n' := by
  obtain ⟨z, hz⟩ := w.nonempty
  obtain ⟨r, le, det⟩ := ((eventually_ge_atTop n).and
    (eventually_all.2 fun l : κ × κ => framed_detects sat iso w a ((c l.1).deg + (c l.2).deg + b) av hz)).exists
  refine (eventually_all.2 fun l => exists_fractionsGlue sat iso w (b + ((c l).deg - a)) r).mono fun n' h M N f S F ι _ t m av' d e => ?_
  have k l : ∃ p ∈ N.deg ((c l).deg + b), ∀ i, (t i).val • p - (c l).val • m i ∈ N.ofOrder I r := by
    obtain ⟨μ, u, v, du, dv, -, sum⟩ := F l
    obtain ⟨A, sum⟩ := (eventually_all.2 fun i => sum (m i)).exists
    choose p dp hp using fun j => h l t (fun i => u j (m i)) av' (fun i => Φ.mem_of_eq (du j _ _ (d i))) fun i i' => by simpa using map_ofOrder (e i i') (u j)
    refine ⟨∑ j ∈ A, v j (p j), sum_mem fun j _ => N.mem_of_eq (dv j _ _ (dp j)), fun i => ?_⟩
    rw [← sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact sum_mem fun j _ => by simpa using map_ofOrder (hp j i) (v j)
  choose p dp hp using k
  obtain ⟨q, hq⟩ := S.glue c p av fun l l' => sub_eq_zero.1 <| (det (l, l') S F).eq_zero hz
    (sub_mem (N.smul_mem' (c l).mem (dp l')) (N.smul_mem' (c l').mem (dp l))) <| ofOrder_of_smul av' fun i => by
      convert sub_mem (Submodule.smul_mem _ (c l).val (hp l' i)) (Submodule.smul_mem _ (c l').val (hp l i)) using 1; module
  exact ⟨q, S.mem_deg fun x z => let ⟨l, n⟩ := av x z; ⟨_, n, hq l ▸ dp l⟩, fun i => ofOrder_anti le <| ofOrder_of_smul av fun l => by
    rw [smul_sub, smul_comm, hq]; exact hp l i⟩

end
end RamanujanBound.Variety.Mod
