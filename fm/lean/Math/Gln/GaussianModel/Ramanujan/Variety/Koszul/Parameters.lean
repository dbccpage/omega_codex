import Gln.GaussianModel.Ramanujan.Variety.Koszul.Depth
import Gln.GaussianModel.Ramanujan.Variety.Dimension.GeneralPosition
import Gln.GaussianModel.Ramanujan.Variety.Dimension.RegularSequences

namespace RamanujanBound.Variety
open CategoryTheory Function Filter Variety.Mod

variable {k : Type} [Field k] {X : Variety k} [X.Projective] {M : X.Mod} {g h : X.G} {D : ℕ} {I : Ideal X.A}

theorem Mod.Deep.injOn (hh : X.Ample h) (d : M.Deep D h g) (ann : I ≤ Module.annihilator X.A M) {t : X.Form}
    (dim : ∀ x ∈ X.zeros I, t.val ∈ x.ideal → x.dim < D) : X.InjOn .univ (M.mul t).hom := by
  obtain ⟨n, hn, u, hu, z⟩ := hh.exists_forms (d := D) ((isClosed_zeros I).sdiff t.isOpen_chart) fun x hx => dim x hx.1 (not_not.1 hx.2)
  exact .of_null <| M.le_of_homog fun a m hm zero => toH_eq_zero.1 <| (d.nsmul n).eq_zero_of_smul (t := t) (hh.nsmul hn) (fun j => (hu j).1)
    (fun x hx ht => z x ⟨le_trans ann hx, not_not.2 ht⟩) (M.toH.map_mem hm) ((map_smul ..).symm.trans ((congrArg _ zero).trans (map_zero _)))

theorem exists_parameter [X.Homog I] {x : X.Point} {t : X.Form} (dim : ∀ y ∈ X.zeros I, y.dim ≤ D)
    (H : ∀ y ∈ X.zeros I, y ≤ x → t.val ∈ y.ideal → y.dim < D) :
    ∃ t' : X.Form, (∀ y ∈ X.zeros I, t'.val ∈ y.ideal → y.dim < D) ∧ ∃ u ∉ x.ideal, ∃ v ∉ x.ideal, u * t'.val - v * t.val ∈ I := by
  obtain ⟨h, hh⟩ := X.exists_ample
  let T := {y | Minimal (· ∈ X.zeros I) y}
  have fin : (T \ .Iic x).Finite := (finite_minimal (isClosed_zeros I)).sdiff
  have off {S : Set X.Point} (fin : S.Finite) {y} (h : ∀ z ∈ S, ¬ z ≤ y) : y ∉ X.zeros (X.vanishing S) := by
    rw [← closure_eq_zeros, ← S.biUnion_of_singleton, fin.closure_biUnion]
    simpa [Point.closure_singleton] using h
  obtain ⟨w, ⟨w₁, w₂⟩, nw⟩ := exists_form (I := X.vanishing (T \ .Iic x) ⊓ X.irr) (J := x.ideal) fun l =>
    (x.isPrime.inf_le.1 l).elim (off fin fun _ => And.right) x.relevant
  obtain ⟨m, z, hz, z₁, nz⟩ := (hh.avoid (I := X.vanishing (T ∩ .Iic x)) fin
    (fun y hy => off ((finite_minimal (isClosed_zeros I)).inter_of_left _) fun z hz l => hy.2 ((hy.1.2 hz.1.1 l).trans hz.2)) 0).exists
  obtain ⟨N, hN⟩ : w.val * z * w.val ∈ I.radical := (zeros_subset_iff (J := .span {w.val * z})).1 (fun y hy => by
    obtain ⟨y', l, min⟩ := exists_minimal_le (isClosed_zeros I) hy
    refine (Ideal.span_singleton_le_iff_mem _).2 (l ((em (y' ≤ x)).elim (fun l => ?_) fun l => ?_))
    exacts [Ideal.mul_mem_left _ _ (mem_vanishing.1 z₁ y' ⟨min, l⟩), Ideal.mul_mem_right _ _ (mem_vanishing.1 w₁ y' ⟨min, l⟩)])
    (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) w₂)
  obtain ⟨n, ⟨z', hz', -, nz'⟩, gen⟩ := ((hh.avoid (I := ⊤) fin (by simp) (-((N + 1) • m • h))).and (hh.eventually_generated (-w.deg - t.deg))).exists
  obtain ⟨w', hw', nw'⟩ := gen x
  have nu : (w.val * w.val) ^ N ∉ x.ideal := mt (x.isPrime.mem_of_pow_mem N) (x.isPrime.mul_notMem nw nw)
  refine ⟨⟨n • h, w' * w.val * t.val + z' * z ^ (N + 1), add_mem (X.mul_mem (X.mul_mem hw' w.mem rfl) t.mem (by module))
    (X.mul_mem hz' (X.pow_mem hz _) (by module))⟩, fun y hy mem => ?_, _, nu, _, x.isPrime.mul_notMem nu (x.isPrime.mul_notMem nw' nw), ?_⟩
  · by_contra! top
    have min : y ∈ T := ⟨hy, fun z hz l => (Point.eq_of_dim_le l ((dim z hz).trans top)).ge⟩
    by_cases l : y ≤ x
    · rw [Ideal.add_mem_iff_left _ (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ (mem_vanishing.1 z₁ y ⟨min, l⟩) _ N.succ_pos))] at mem
      exact top.not_gt (H y hy l ((y.isPrime.mem_or_mem mem).resolve_left fun m => x.isPrime.mul_notMem nw' nw (l m)))
    · rw [Ideal.add_mem_iff_right _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (mem_vanishing.1 w₁ y ⟨min, l⟩)))] at mem
      exact y.isPrime.mul_notMem (nz' y ⟨min, l⟩) (mt (y.isPrime.mem_of_pow_mem _) (nz y ⟨min, l⟩)) mem
  · convert I.mul_mem_left (z' * z) hN using 1
    ring

theorem Mod.Deep.regularSeq_of_dim (hh : X.Ample h) (d : M.Deep X.dim h g) (s : List X.Form)
    (dim : ∀ x ∈ X.zeros (.ofList (s.map Form.val)), x.dim + s.length ≤ X.dim) : X.RegularSeq M (s.map Form.val) := by
  have zeros (y : X.Point) : y ∈ X.zeros (.ofList (s.map Form.val)) ↔ ∀ t ∈ s, t.val ∈ y.ideal := by simp [Ideal.span_le, Set.subset_def]
  refine regularSeq_iff_seqAt.2 fun x hx => ?_
  let Loc (I J : Ideal X.A) := ∃ u ∉ x.ideal, ∀ a ∈ I, u * a ∈ J
  have loc {I J} (l : Loc I J) : ∃ u ∉ x.ideal, ∀ m ∈ (I • ⊤ : Submodule X.A M), u • m ∈ (J • ⊤ : Submodule X.A M) := l.imp fun u H => ⟨H.1, fun m hm =>
    Submodule.smul_induction_on (p := (u • · ∈ _)) hm (fun a ha m _ => mul_smul u a m ▸ Submodule.smul_mem_smul (H.2 a ha) trivial)
      fun a b ha hb => smul_add u a b ▸ add_mem ha hb⟩
  have sup {I J a b u v} (l : Loc I J) (nu : u ∉ x.ideal) (e : u * a - v * b ∈ J) : Loc (I ⊔ .span {a}) (J ⊔ .span {b}) := by
    obtain ⟨w, nw, H⟩ := l
    refine ⟨_, x.isPrime.mul_notMem nu nw, fun c hc => ?_⟩
    rw [sup_comm, Ideal.mem_span_singleton_sup] at hc ⊢
    obtain ⟨c, i, hi, rfl⟩ := hc
    exact ⟨w * c * v, _, add_mem (J.mul_mem_left (w * c) e) (J.mul_mem_left u (H i hi)), by ring⟩
  suffices ∀ (I J : Ideal X.A) [X.Homog I] D g, (M.modIdeal I).Deep D h g → (∀ y ∈ X.zeros I, y.dim ≤ D) → x ∈ X.zeros I →
      (∀ y ∈ X.zeros I, y ≤ x → (∀ t ∈ s, t.val ∈ y.ideal) → y.dim + s.length ≤ D) → Loc I J → Loc J I →
      SeqAt x.ideal.primeCompl M J (s.map Form.val) from
    have refl : Loc ⊥ ⊥ := ⟨1, x.ideal.one_notMem, by simp⟩
    this ⊥ ⊥ _ _ ((deep_congr (M.toQuot _) (.of_bijective (Submodule.quotEquivOfEqBot _ (Submodule.bot_smul ⊤)).symm.bijective)).1 d)
      (fun y _ => y.dim_le) (by simp) (fun y _ _ m => dim y ((zeros y).2 m)) refl refl
  rw [zeros] at hx
  clear zeros dim d
  induction s with
  | nil => intros; trivial
  | cons t s ih =>
    intro I J _ D g d top hI dim IJ JI
    obtain ⟨ht, hs⟩ := List.forall_mem_cons.1 hx
    obtain ⟨D, rfl⟩ := Nat.exists_eq_add_one.2 (lt_of_lt_of_le (Nat.succ_pos _) (dim x hI le_rfl hx))
    obtain ⟨t', low, u, nu, v, nv, e⟩ := exists_parameter (x := x) (t := t) top fun y hy l m => by
      obtain ⟨z, a, b, c, _⟩ := Point.krull s.get l fun j => hs _ (s.get_mem j)
      have := dim z (mem_zeros_of_le hy a) b (List.forall_mem_cons.2 ⟨a m, List.forall_mem_iff_get.2 c⟩)
      simp only [Fintype.card_fin, List.length_cons] at *
      omega
    have same {y} (hy : y ∈ X.zeros I) (l : y ≤ x) : t'.val ∈ y.ideal ↔ t.val ∈ y.ideal := by
      rw [← y.isPrime.mul_mem_left_iff (mt (@l u) nu), ← y.isPrime.mul_mem_left_iff (y := t.val) (mt (@l v) nv)]
      exact ⟨fun m => (Submodule.sub_mem_iff_right _ m).1 (hy e), fun m => (Submodule.sub_mem_iff_left _ m).1 (hy e)⟩
    have inj := d.injOn hh (fun a ha => Module.mem_annihilator.2 <| (Submodule.mkQ_surjective _).forall.2 fun m =>
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.smul_mem_smul ha trivial)) low
    refine ⟨fun m hm => ?_, ?_⟩
    · obtain ⟨a, na, ha⟩ := loc JI
      obtain ⟨b, nb, hb⟩ := loc IJ
      obtain ⟨c, nc, hc⟩ := X.injOn_iff.1 inj x trivial (Submodule.Quotient.mk ((u * a) • m)) <| (Submodule.Quotient.mk_eq_zero _).2 <| by
        convert add_mem (Submodule.smul_mem_smul e (Submodule.mem_top (x := a • m))) (Submodule.smul_mem _ v (ha _ hm)) using 1
        module
      exact ⟨_, x.isPrime.mul_notMem nb (x.isPrime.mul_notMem nc (x.isPrime.mul_notMem nu na)), by
        simpa only [mul_smul] using hb (c • (u * a) • m) ((Submodule.Quotient.mk_eq_zero _).1 hc)⟩
    obtain ⟨r, hr⟩ := (eventually_deep hh (D + 1) g (g + t'.deg)).exists
    let f : M.modIdeal I ⟶ M.modIdeal (I ⊔ .span {t'.val}) := quotMap (𝟙 M) _ _ (Submodule.smul_mono_left le_sup_left)
    have E : X.ShortExact ((M.modIdeal I).mul t').hom (twistMap f t'.deg).hom := .of_on inj (.of_exact <| (Submodule.mkQ_surjective _).forall.2 fun m => by
      refine (Submodule.Quotient.mk_eq_zero (x := m) _).trans (.trans ?_ (Submodule.mkQ_surjective _).exists.symm)
      rw [Submodule.sup_smul, Submodule.ideal_span_singleton_smul, ← Submodule.comap_map_mkQ]
      exact ⟨by rintro ⟨_, ⟨n, -, rfl⟩, e⟩; exact ⟨n, e⟩, fun ⟨n, e⟩ => ⟨_, ⟨n, trivial, rfl⟩, e⟩⟩)
      (.of_surjective (.of_comp (g := Submodule.mkQ _) (Submodule.mkQ_surjective _)))
    have both {y} (hy : y ∈ X.zeros (I ⊔ .span {t'.val})) : y ∈ X.zeros I ∧ t'.val ∈ y.ideal := by simpa using hy
    have ⟨w, nw, hw⟩ := IJ
    exact ih hs _ _ D _ (deep_twist.1 (deep₃ E (d.sub r) (deep_twist.2 (add_sub_right_comm g .. ▸ (hr _ d).of_le D.le_succ))))
      (fun y hy => Nat.le_of_lt_succ (low y (both hy).1 (both hy).2)) (by simpa using ⟨hI, (same hI le_rfl).2 ht⟩)
      (fun y hy l m => Nat.le_of_succ_le_succ (dim y (both hy).1 l (List.forall_mem_cons.2 ⟨(same (both hy).1 l).1 (both hy).2, m⟩)))
      (sup (v := w * v) IJ (x.isPrime.mul_notMem nw nu) (by simpa only [mul_sub, mul_assoc] using hw _ e)) (sup JI nv (sub_mem_comm_iff.1 e))

theorem RegularSeq.dim_add_length_le {s : List X.A} (reg : X.RegularSeq X.A s) {x : X.Point} (hx : x ∈ X.zeros (.ofList s)) :
    x.dim + s.length ≤ X.dim := by
  have r := (isWeaklyRegular_iff_seqAt x.ideal.primeCompl (Algebra.linearMap X.A x.Ring)).2 (regularSeq_iff_seqAt.1 reg x hx)
  replace r := RingTheory.Sequence.IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal x.Ring
    (List.forall_mem_map.2 fun a ha => (IsLocalization.AtPrime.to_map_mem_maximal_iff x.Ring x.ideal a).2 (hx (Ideal.subset_span ha)))
    ((RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff x.Ring x.Ring s).2 r)
  have := Ideal.Quotient.nontrivial_iff.2 (show Ideal.ofList (s.map (algebraMap X.A x.Ring)) ≠ ⊤ by simpa using r.top_ne_smul.symm)
  have := (le_add_of_nonneg_left ringKrullDim_nonneg_of_nontrivial).trans_eq (ringKrullDim_add_length_eq_ringKrullDim_of_isRegular _ r)
  obtain ⟨y, l, e⟩ := x.exists_height_eq
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height x.ideal, e, List.length_map] at this
  have : s.length ≤ y.dim - x.dim := mod_cast this
  have := y.dim_le
  have := x.dim_le
  omega

theorem Mod.Deep.regularSeq (hh : X.Ample h) (d : M.Deep X.dim h g) {s : List X.Form} (reg : X.RegularSeq X.A (s.map Form.val)) :
    X.RegularSeq M (s.map Form.val) := d.regularSeq_of_dim hh s fun _ hx => by simpa using reg.dim_add_length_le hx

end RamanujanBound.Variety
