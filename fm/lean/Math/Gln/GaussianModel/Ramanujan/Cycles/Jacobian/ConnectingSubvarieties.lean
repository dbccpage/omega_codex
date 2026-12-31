import Gln.GaussianModel.Ramanujan.Cycles.AdditiveFunctions
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.EulerCharacteristic
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.SerreTheorems
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.GoodDegrees
import Gln.GaussianModel.Ramanujan.Variety.Dimension.Basic
import Gln.GaussianModel.Ramanujan.Variety.Points.LargeDegrees

namespace RamanujanBound.Jacobian

open Variety Filter Module CategoryTheory

variable {k : Type} [Field k] {X : Variety k} [X.Projective] {x y : X.Point} {g h : X.G} {a f : X.A} {m : ℕ} {I J : Ideal X.A}

instance [X.Homog I] [X.Homog J] : X.Homog (I.colon J) :=
  have (M : X.Mod) (S T) [M.Homog S] [M.Homog T] : X.Homog (S.colon T) := inferInstance
  this X.O I J

theorem eventually_mem (hh : X.Polarises h) [X.Homog I] (e : ∀ x : X.Point, ¬ I ≤ x.ideal) (g : X.G) :
    ∀ᶠ n : ℕ in atTop, ∀ a ∈ X.deg (g + n • h), a ∈ I :=
  hh.eventually_mem X.O (S := I) (null_quotient.2 fun _ _ ha =>
    (zeros_eq_empty_iff.1 (Set.eq_empty_of_forall_notMem e) ha).imp fun _ => I.mul_mem_right _) g

omit [X.Projective] in
theorem finrank_map (W : Submodule k (X.A ⧸ x.ideal)) (h : a ∉ x.ideal) :
    finrank k (W.map (LinearMap.mulLeft k (Ideal.Quotient.mk _ a))) = finrank k W :=
  (W.equivMapOfInjective _ (mul_right_injective₀ (mt Ideal.Quotient.eq_zero_iff_mem.1 h))).finrank_eq.symm

theorem finrank_lt (gen : X.Generated h) (l : x ≤ y) (hf : f ∈ X.deg h) (fx : f ∉ x.ideal) (fy : f ∈ y.ideal) :
    StrictMono fun n : ℕ => finrank k (x.sheaf.deg (n • h)) := strictMono_nat_of_lt_succ fun n => by
  refine (finrank_map _ fx).ge.trans_lt (Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge ?_ fun c => ?_))
  · rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨f * a, X.mul_mem hf ha (by module), rfl⟩
  obtain ⟨t, ht, ty⟩ := gen.nsmul (n + 1) y
  obtain ⟨_, ⟨a, -, rfl⟩, e⟩ := c ⟨t, ht, rfl⟩
  exact ty ((y.ideal.sub_mem_iff_right (y.ideal.mul_mem_right a fy)).1 (l (Ideal.Quotient.eq.1 e)))

theorem mem_of_regular (hh : X.Polarises h) (gen : X.Generated h) (l : x ≤ y) (hf : f ∈ X.deg h) (fx : f ∉ x.ideal) (fy : f ∈ y.ideal)
    (ha : a ∈ X.deg (m • h)) (H : ∀ w, x ≤ w → ∃ s ∉ w.ideal, s * a ∈ .span {f ^ (m + 1)} ⊔ x.ideal) : a ∈ x.ideal := by
  by_contra ax
  have : X.Homog (.span {a}) := X.homog_span (by simpa using ⟨_, ha⟩)
  have : X.Homog (.span {f ^ (m + 1)}) := X.homog_span (by simpa using ⟨_, X.pow_mem hf _⟩)
  obtain ⟨n, hn⟩ := (eventually_mem hh (I := (Ideal.span {f ^ (m + 1)} ⊔ x.ideal).colon (Ideal.span {a})) (fun w c => by
    obtain ⟨s, sw, hs⟩ := H w fun b hb => c (Ideal.mem_colon_span_singleton.2 (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ hb)))
    exact sw (c (Ideal.mem_colon_span_singleton.2 hs))) h).exists
  refine (finrank_lt gen l hf fx fy n.lt_add_one).not_ge ?_
  refine (finrank_map _ ax).ge.trans (.trans (Submodule.finrank_mono ?_) (finrank_map _ (mt (x.isPrime.mem_of_pow_mem (m + 1)) fx)).le)
  rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  obtain ⟨w, p, hp, e⟩ := Ideal.mem_span_singleton_sup.1 (Ideal.mem_colon_span_singleton.1 (hn v (succ_nsmul' h n ▸ hv)))
  refine ⟨_, ⟨X.O.proj (n • h) w, X.O.proj_mem .., rfl⟩, Ideal.Quotient.eq.2 ?_⟩
  have e := congrArg (X.O.proj ((m + 1) • h + n • h)) e
  rw [X.O.proj_of_mem (X.mul_mem hv ha (by module)), map_add, mul_comm, ← smul_eq_mul, X.O.proj_add_smul (X.pow_mem hf _)] at e
  simpa [mul_comm a, ← e] using X.O.proj_mem_of_mem (S := x.ideal) hp _

theorem exists_divisor (d : 2 ≤ x.dim) (l : x ≤ y) (my : IsMax y) (ax : a ∉ x.ideal) : ∃ z, x < z ∧ z ≤ y ∧ a ∉ z.ideal := by
  obtain ⟨h, hh⟩ := X.exists_ample
  have lt {z : X.Point} {b} (l : x ≤ z) (bx : b ∉ x.ideal) (bz : b ∈ z.ideal) : x < z := l.lt_of_ne fun e => bx (e ▸ bz)
  have fin := finite_top_dim (n := x.dim - 1) ((isClosed_Ici (a := x)).inter (X.isClosed_zeros (.span {a}))) fun z hz =>
    Nat.le_sub_one_of_lt (Point.dim_lt (lt hz.1 ax (by simpa using hz.2)))
  obtain ⟨n, b, hb, b_y, out⟩ := (hh.avoid (I := y.ideal) (fin.insert x) (fun z hz c => by
    have := Point.dim_anti (x := y) c
    have := Point.dim_eq_zero.2 my
    rcases hz with rfl | ⟨-, e⟩ <;> omega) 0).exists
  obtain ⟨z, xz, zy, bz, dz⟩ := Point.krull (fun _ : Unit => ⟨_, b, hb⟩) l fun _ => b_y
  have xz := lt xz (out x (.inl rfl)) (bz ())
  have := Point.dim_lt xz
  exact ⟨z, xz, zy, fun az => out z (.inr ⟨⟨xz.le, by simpa⟩, by simp at dz; omega⟩) (bz ())⟩

theorem exists_split (K : Ideal X.A) [X.Homog K] (S : Set X.Point) (hS : ∀ z ∈ X.zeros K, ∀ w, z ≤ w → (z ∈ S ↔ w ∈ S)) :
    ∃ I J, X.Homog I ∧ X.Homog J ∧ K ≤ I ∧ K ≤ J ∧ I * J ≤ K ∧ X.zeros I ⊆ S ∧ X.zeros J ⊆ Sᶜ := by
  obtain ⟨t, ht⟩ := exists_finset_generic (X.isClosed_zeros K)
  have closed (S : Set X.Point) (hS : ∀ z ∈ X.zeros K, ∀ w, z ≤ w → (z ∈ S ↔ w ∈ S)) : IsClosed (X.zeros K ∩ S) := by
    convert (t.finite_toSet.inter_of_left S).isClosed_biUnion fun z _ => isClosed_Ici (a := z)
    ext w
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_Ici, Finset.mem_coe, exists_prop]
    have (z) (h : z ∈ t) := hS z ((ht z).2 ⟨z, h, le_rfl⟩) w
    rw [ht]
    clear ht hS
    grind
  obtain ⟨I, _, hI⟩ := isClosed_iff_zeros.1 (closed S hS)
  obtain ⟨J, _, hJ⟩ := isClosed_iff_zeros.1 (closed Sᶜ fun z h w l => (hS z h w l).not)
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg
    (zeros_subset_iff.1 (show X.zeros K ⊆ X.zeros (I * J) by rw [zeros_mul, hI, hJ, Set.inter_union_compl])) (IsNoetherian.noetherian _)
  refine ⟨K ⊔ I ^ n, K ⊔ (J * X.irr) ^ n, inferInstance, inferInstance, le_sup_left, le_sup_left, ?_, fun z hz => ?_, fun z hz => ?_⟩
  · rw [Ideal.sup_mul, Ideal.mul_sup (I ^ n), ← mul_pow, ← mul_assoc]
    exact sup_le (Ideal.mul_le_inf.trans inf_le_left) (sup_le (Ideal.mul_le_inf.trans inf_le_right) hn)
  · exact (hI.le (z.isPrime.le_of_pow_le (le_sup_right.trans hz))).2
  · exact (hJ.le ((z.isPrime.mul_le.1 (z.isPrime.le_of_pow_le (le_sup_right.trans hz))).resolve_right z.relevant)).2

theorem exists_vanishing [X.Homog I] [X.Homog J] (hf : f ∈ X.deg (g + h)) (fx : f ∉ x.ideal) (good : x.sheaf.Good g)
    (big : x.sheaf.h 1 (-h) < finrank k (x.sheaf.deg g)) (hI : .span {f} ⊔ x.ideal ≤ I) (hJ : .span {f} ⊔ x.ideal ≤ J)
    (mul : I * J ≤ .span {f} ⊔ x.ideal) (irr : X.irr ≤ (I ⊔ J).radical) :
    ∃ a ∈ X.deg g, a ∉ x.ideal ∧ (I.mkQ a ∈ X.torsion _ ∨ J.mkQ a ∈ X.torsion _) := by
  rw [sup_le_iff, Ideal.span_singleton_le_iff_mem] at hI hJ
  let P := (X.O.quot I).prod (X.O.quot J)
  let φ : x.sheaf.twist (-(g + h)) ⟶ x.sheaf := ⟨LinearMap.lsmul X.A _ f, fun m => x.sheaf.smul_mem' hf m (by abel)⟩
  let ψ : x.sheaf ⟶ P := ⟨(Submodule.factor hI.2).prod (Submodule.factor hJ.2), by rintro _ _ ⟨a, h, rfl⟩; exact ⟨⟨a, h, rfl⟩, a, h, rfl⟩⟩
  let χ : x.sheaf ⟶ P := ⟨(Submodule.factor hI.2).prod 0, fun m => ⟨(ψ.map_mem m).1, zero_mem _⟩⟩
  have E : X.ShortExact φ.hom ψ.hom := by
    have zero {N : X.Mod} {c : N} (e : c = 0) : c ∈ X.torsion N := e ▸ zero_mem _
    constructor
    · rintro ⟨c⟩ e
      exact zero (N := x.sheaf) (Ideal.Quotient.eq_zero_iff_mem.2 ((x.isPrime.mem_or_mem (Ideal.Quotient.eq_zero_iff_mem.1 e)).resolve_left fx))
    · rintro ⟨c⟩
      exact zero (N := P) <|
        Prod.ext (Ideal.Quotient.eq_zero_iff_mem.2 (I.mul_mem_right c hI.1)) (Ideal.Quotient.eq_zero_iff_mem.2 (J.mul_mem_right c hJ.1))
    · rintro ⟨c⟩ z a ha
      obtain ⟨r, hr⟩ := irr ha
      obtain ⟨i, hi, j, hj, e⟩ := Submodule.mem_sup.1 hr
      have cI : c ∈ I := Ideal.Quotient.eq_zero_iff_mem.1 (congrArg Prod.fst z)
      have cJ : c ∈ J := Ideal.Quotient.eq_zero_iff_mem.1 (congrArg Prod.snd z)
      obtain ⟨w, p, hp, e'⟩ := Ideal.mem_span_singleton_sup.1 (mul (add_mem (Ideal.mul_mem_mul hi cJ) (Ideal.mul_mem_mul cI hj)))
      exact ⟨r, x.ideal.mkQ w, (Ideal.Quotient.eq.2 (show a ^ r * c - f * w ∈ x.ideal by convert hp; linear_combination -e' - c * e)).symm⟩
    · rintro ⟨⟨c⟩, ⟨d⟩⟩ a ha
      obtain ⟨r, hr⟩ := irr ha
      obtain ⟨i, hi, j, hj, e⟩ := Submodule.mem_sup.1 hr
      refine ⟨r, x.ideal.mkQ (j * c + i * d), Prod.ext (Ideal.Quotient.eq.2 ?_) (Ideal.Quotient.eq.2 ?_)⟩
      · convert I.mul_mem_right (d - c) hi using 1; simp [← e]; ring
      · convert J.mul_mem_right (c - d) hj using 1; simp [← e]; ring
  have := (Coherent.of_finite (X := X) (M := x.sheaf)).finite_H (M := x.sheaf.twist (-(g + h))) 1 g
  let θ := χ ≫ P.toH ≫ E.delta 0
  rw [show -h = g + -(g + h) by abel, ← Mod.h_twist] at big
  obtain ⟨⟨_, a, ha, rfl⟩, z, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot <| LinearMap.ker_ne_bot_of_finrank_lt
    (f := (θ.hom.restrictScalars k).restrict (p := x.sheaf.deg g) (q := ((x.sheaf.twist (-(g + h))).H 1).deg g) fun _ => θ.map_mem) big
  obtain ⟨_, hc, e⟩ := E.exists₃ ((χ ≫ P.toH).map_mem ⟨a, ha, rfl⟩) (congrArg Subtype.val z)
  obtain ⟨_, ⟨b, hb, rfl⟩, rfl⟩ := good.exists hc
  have t : ψ (x.ideal.mkQ b) - χ (x.ideal.mkQ a) ∈ X.torsion P := by rw [← toH_eq_zero, map_sub, sub_eq_zero, ← mapH_toH]; exact e
  by_cases bx : b ∈ x.ideal
  · exact ⟨b - a, sub_mem hb ha, fun c => ne (Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.2 ((x.ideal.sub_mem_iff_right bx).1 c))),
      .inl (map_mem_torsion (.fst X.A _ _) t)⟩
  · exact ⟨b, hb, bx, .inr (sub_zero (J.mkQ b) ▸ map_mem_torsion (.snd X.A _ _) t)⟩

theorem connected (d : 2 ≤ x.dim) {S : Set X.Point} (hS : ∀ z, x < z → ∀ w, z ≤ w → (z ∈ S ↔ w ∈ S)) {y' : X.Point}
    (l : x ≤ y) (l' : x ≤ y') (my : IsMax y) (my' : IsMax y') (yS : y ∈ S) : y' ∈ S := by
  by_contra yS'
  obtain ⟨h, f, hh, gen, hf, fy, fx⟩ : ∃ h f, X.Polarises h ∧ X.Generated h ∧ f ∈ X.deg h ∧ f ∈ y.ideal ⊓ y'.ideal ∧ f ∉ x.ideal := by
    obtain ⟨h, hh, gen⟩ := X.exists_polarises_generated
    have out {y : X.Point} (my : IsMax y) : ¬ y ≤ x := fun c => by have := Point.dim_eq_zero.2 (my.mono c); omega
    obtain ⟨n, n0, f, hf, fy, fx⟩ := ((eventually_ne_atTop 0).and (hh.ample.avoid (I := y.ideal ⊓ y'.ideal) (Set.finite_singleton x)
      (by rintro _ rfl c; exact (Ideal.IsPrime.inf_le inferInstance |>.1 c).elim (out my) (out my')) 0)).exists
    exact ⟨_, f, hh.nsmul n0, gen.nsmul n, by simpa using hf, fy, fx x rfl⟩
  obtain ⟨m, good, big⟩ := ((hh.eventually_good x.sheaf 0).and
    ((finrank_lt gen l hf fx fy.1).tendsto_atTop.eventually_gt_atTop (x.sheaf.h 1 (-h)))).exists
  have : X.Homog (.span {f ^ (m + 1)}) := X.homog_span (by simpa using ⟨_, X.pow_mem hf _⟩)
  have fx' := mt (x.isPrime.mem_of_pow_mem (m + 1)) fx
  obtain ⟨I, J, _, _, hI, hJ, mul, IS, JS⟩ := exists_split (.span {f ^ (m + 1)} ⊔ x.ideal) S fun z hz => by
    rw [mem_zeros, sup_le_iff, Ideal.span_singleton_le_iff_mem] at hz
    exact hS z (lt_of_le_of_ne hz.2 fun e => fx' (e ▸ hz.1))
  obtain ⟨a, ha, ax, t⟩ := exists_vanishing (succ_nsmul h m ▸ X.pow_mem hf (m + 1)) fx' (zero_add (m • h) ▸ good) big hI hJ mul <|
    zeros_eq_empty_iff.1 <| Set.eq_empty_of_forall_notMem fun z hz => JS (zeros_sup.le hz).2 (IS (zeros_sup.le hz).1)
  have key {I J : Ideal X.A} {y} (t : I.mkQ a ∈ X.torsion _) (mul : I * J ≤ .span {f ^ (m + 1)} ⊔ x.ideal) (l : x ≤ y) (my : IsMax y)
      (fy : f ∈ y.ideal) (out : ∀ w ∈ X.zeros J, ¬ (y ∈ S ↔ w ∈ S)) : False := by
    obtain ⟨z, xz, zy, az⟩ := exists_divisor d l my (x.isPrime.mul_notMem ax fx)
    refine az (z.ideal.mul_mem_right _ (mem_of_regular hh gen zy hf (mt (z.ideal.mul_mem_left _) az) fy ha fun w zw => ?_))
    obtain ⟨j, hj, jw⟩ := SetLike.not_le_iff_exists.1 fun c : J ≤ w.ideal => out w c ((hS z xz y zy).symm.trans (hS z xz w zw))
    obtain ⟨s, sw, hs⟩ := mem_torsion_iff_forms.1 t w
    refine ⟨s.val * j, w.isPrime.mul_notMem sw jw, sup_le_sup_left (show x.ideal ≤ z.ideal from xz.le) _ (mul ?_)⟩
    exact mul_right_comm s.val a j ▸ Ideal.mul_mem_mul (Ideal.Quotient.eq_zero_iff_mem.1 hs) hj
  rcases t with t | t
  · exact key t mul l my fy.1 fun w hw e => JS hw (e.1 yS)
  · exact key t (mul_comm I J ▸ mul) l' my' fy.2 fun w hw e => yS' (e.2 (IS hw))

end RamanujanBound.Jacobian
