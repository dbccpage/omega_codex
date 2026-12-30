import Gln.GaussianModel.Ramanujan.Variety.Dimension.Constructions

noncomputable section
namespace RamanujanBound.Variety
open Function

section
variable {k k' k'' : Type} [CommRing k] [CommRing k'] [CommRing k''] {X : Variety k} {Y : Variety k'} {W : Variety k''} {h : X.G}

class Map.Affine (f : Map Y X) : Prop where
  out : X.irr.map f.ring ≤ Y.irr.radical

class Map.Finite (f : Map Y X) : Prop where
  out (y : Y.Point) (g : Y.G) : ∃ h ∈ (f.pt y).cone, g + f.deg h ∈ y.cone

theorem Map.Affine.mem_radical (f : Map Y X) [h : f.Affine] {a : X.A} (m : a ∈ X.irr.radical) : f.ring a ∈ Y.irr.radical :=
  Ideal.radical_le_radical_iff.2 h.out (Ideal.map_radical_le _ (Ideal.mem_map_of_mem _ m))

theorem Point.exists_nsmul_mem_cone [X.Projective] (x : X.Point) {s : X.Form} (hs : s.val ∈ X.irr.radical) (n : s.val ∉ x.ideal) (g : X.G) :
    ∃ r : ℕ, g + r • s.deg ∈ x.cone := by
  obtain ⟨z, ⟨le, n⟩, max⟩ := exists_maximal_of_wellFoundedGT (fun z => x ≤ z ∧ s.val ∉ z.ideal) ⟨x, le_rfl, n⟩
  obtain ⟨l, ⟨a, ha, na⟩, b, hb, nb⟩ := z.exists_add_mem_cone g
  have : X.Homog (.span {a}) := X.homog_span fun _ e => ⟨l, e ▸ ha⟩
  obtain ⟨r, m⟩ := (zeros_subset_iff (I := .span {a} ⊔ z.ideal) (J := .span {s.val})).1 (fun w c => by
    simp only [mem_zeros, sup_le_iff, Ideal.span_singleton_le_iff_mem] at c ⊢
    exact by_contra fun n => na (max ⟨le.trans c.2, n⟩ c.2 c.1)) (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hs.choose_spec)
  rw [← pow_succ', ← pow_mul] at m
  generalize _ * r = r at m
  obtain ⟨c, d, hd, e⟩ := Ideal.mem_span_singleton_sup.1 m
  refine ⟨r, b * X.O.proj (r • s.deg - l) c, X.mul_mem hb (X.O.proj_mem ..), fun m => n (z.isPrime.mem_of_pow_mem r ?_)⟩
  rw [← X.O.proj_of_mem (X.pow_mem s.mem r), ← e, map_add, ← smul_eq_mul, X.O.proj_smul_right ha]
  exact add_mem (z.ideal.mul_mem_right _ ((z.isPrime.mem_or_mem (le m)).resolve_left nb)) (X.O.proj_mem_of_mem (S := z.ideal) hd _)

instance : (Map.id X).Affine := ⟨(Ideal.map_id _).trans_le Ideal.le_radical⟩
instance (I : Ideal X.A) [X.Homog I] : (X.cutMap I).Affine := ⟨Ideal.le_radical⟩
instance (K : Type) [CommRing K] [Algebra k K] : (X.extendMap K).Affine := ⟨Ideal.le_radical⟩
instance (f : Map Y X) (g : Map W Y) [f.Affine] [g.Affine] : (f.comp g).Affine :=
  ⟨Ideal.map_le_iff_le_comap.2 fun _ m => Map.Affine.mem_radical g (Map.Affine.mem_radical f (Ideal.le_radical m))⟩

instance (f : Map Y X) [Y.Projective] [f.Affine] : f.Finite := by
  refine ⟨fun y g => ?_⟩
  obtain ⟨s, m, n⟩ := (f.pt y).exists_form
  obtain ⟨r, h⟩ := y.exists_nsmul_mem_cone (s := f.form s) (Map.Affine.mem_radical f (Ideal.le_radical m)) ((f.mem_pt s.mem).not.1 n) g
  exact ⟨r • s.deg, nsmul_mem (show s.deg ∈ (f.pt y).cone from ⟨_, s.mem, n⟩) r, by rwa [map_nsmul]⟩

instance (f : Map Y X) (g : Map W Y) [f.Finite] [g.Finite] : (f.comp g).Finite := by
  refine ⟨fun w l => ?_⟩
  obtain ⟨a, -, ha⟩ := Map.Finite.out (f := g) w l
  obtain ⟨b, m, hb⟩ := Map.Finite.out (f := f) (g.pt w) (-a)
  exact ⟨b, by rwa [f.pt_comp], by simpa [add_assoc] using add_mem ha (g.mem_cone hb)⟩

variable (f : Map Y X)

theorem Map.affine_of_polarises (hh : X.Generated h) (p : Y.Polarises (f.deg h)) : f.Affine :=
  ⟨Ideal.map_le_iff_le_comap.2 <| (generated_iff.1 hh).trans <| (Y.irr.radical_isRadical.comap _).radical_le_iff.2 <|
    Ideal.span_le.2 fun _ m => p.mem_radical (f.map_mem m)⟩

theorem Map.finite_of_ample (hh : X.Ample h) (p : Y.Ample (f.deg h)) : f.Finite :=
  ⟨fun y g => ((hh (f.pt y) 0).and (p y g)).exists.elim fun n c => ⟨n • h, by simpa using c⟩⟩

theorem Ample.comap_finite [f.Finite] (hh : X.Ample h) : Y.Ample (f.deg h) := fun y g => by
  obtain ⟨a, -, ha⟩ := Map.Finite.out (f := f) y g
  exact (hh (f.pt y) (-a)).mono fun n hb => by simpa [add_assoc] using add_mem ha (f.mem_cone hb)

theorem Map.affine_of_finite [X.Projective] [Y.Projective] [f.Finite] (t : Y.torsion Y.A ≤ Y.irr.radical) : f.Affine :=
  have ⟨_, p, gen⟩ := X.exists_polarises_generated
  f.affine_of_polarises gen ((p.ample.comap_finite f).polarises t)

theorem Ample.eventually_sub_sum [X.Projective] (hh : X.Ample h) {ι : Type} [Fintype ι] {s : ι → X.Form} (hs : ∀ x : X.Point, ∃ i, (s i).val ∉ x.ideal)
    (g : X.G) : ∀ᶠ n : ℕ in .atTop, ∀ a ∈ X.deg (g + n • h), ∃ v : ι → X.A, (∀ i, v i ∈ X.deg (g + n • h - (s i).deg)) ∧
      a - ∑ i, (s i).val * v i ∈ X.torsion X.A := by
  let π := X.cutMap (X.torsion X.A)
  have p := (hh.comap π surjective_id).polarises fun a m => by
    rw [show a = 0 from torsion_quot_torsion.le fun b i => m _ (Ideal.mem_map_of_mem _ i)]
    exact zero_mem _
  filter_upwards [p.eventually_smul (O _) (s := fun i => π.form (s i)) (fun y => (hs (π.pt y)).imp fun i => (π.mem_pt (s i).mem).not.1) g] with n H a ha
  obtain ⟨w, hw, e⟩ := H _ (π.map_mem ha)
  choose v hv e' using hw
  refine ⟨v, hv, Ideal.Quotient.eq.1 (e.symm.trans ?_)⟩
  simp only [← e', map_sum]; rfl

theorem Map.coherent_of_bijOn {Y : Variety k} [X.Projective] [Y.Projective] (f : Map Y X) [f.Linear] [f.Affine] {M : Y.Mod} {N : X.Mod}
    (hM : Y.Coherent M) (u : N →ₛₗ[f.ring] M) (bij : ∀ g, Set.BijOn u (N.deg g) (M.deg (f.deg g))) : X.Coherent N := by
  have := Projective.noetherian X
  obtain ⟨h, p, gen⟩ := X.exists_polarises_generated
  obtain ⟨_, s, hs, free⟩ := gen.exists_forms
  obtain ⟨M', _, fg, null⟩ := hM.exists_homog
  obtain ⟨_, d, v, hv, span⟩ := M.exists_generators fg
  obtain ⟨n₀, H⟩ := Filter.eventually_atTop.1 <| Filter.eventually_all.2 fun i =>
    (p.ample.comap_finite f).eventually_sub_sum (s := fun j => f.form ⟨h, s j, hs j⟩)
      (fun y => ((irr_le_radical_span fun j => ⟨h, s j, hs j⟩).1 free (f.pt y)).imp fun j => (f.mem_pt (hs j)).not.1) (-d i)
  let u' : N →ₗ[k] M := ⟨u.toAddHom, fun c m => show u _ = c • u m by rw [← algebraMap_smul X.A c m, u.map_smulₛₗ]; simp [Linear.commutes]⟩
  let U (n : ℕ) := N.deg (n • h) ⊓ (M'.restrictScalars k).comap u'
  have fin (n) : (U n).FG := by
    have := Module.Finite.iff_fg.2 fg
    refine Submodule.fg_of_fg_map_of_fg_inf_ker u' ((((M.sub M').fg_deg (f.deg (n • h))).map (M'.subtype.restrictScalars k)).of_le ?_)
      (Submodule.fg_bot.of_le fun m c => (bij _).injOn c.1.1 (zero_mem _) (c.2.trans u.map_zero.symm))
    exact Submodule.map_le_iff_le_comap.2 fun m c => ⟨⟨_, c.2⟩, (bij _).mapsTo c.1, rfl⟩
  let S := Submodule.span X.A (↑(⨆ n : Fin (n₀ + 1), U n) : Set N)
  refine ⟨S, (Submodule.fg_iSup _ fun _ => fin _).span, S.mkQ_surjective.forall.2 fun m => mem_torsion_iff_forms.2 fun x => ?_⟩
  obtain ⟨a, ha, na⟩ := gen x
  let T := (Submodule.torsion' X.A (N ⧸ S) (Submonoid.powers a)).comap S.mkQ
  have sat {m} (j : ℕ) : a ^ j • m ∈ T → m ∈ T := fun ⟨b, e⟩ => ⟨b * ⟨_, j, rfl⟩, (mul_smul ..).trans e⟩
  obtain ⟨r, irr⟩ := Affine.mem_radical f (p.mem_radical ha)
  have key (i) (n : ℕ) : ∀ b ∈ Y.deg (f.deg (n • h) - d i), b • v i ∈ (N.deg (n • h) ⊓ T.restrictScalars k).map u' := by
    induction n using Nat.strong_induction_on with | _ n ih =>
    intro b hb
    obtain ⟨m, hm, e⟩ := (bij _).surjOn (M.smul_mem' hb (hv i) (sub_add_cancel ..))
    refine ⟨m, ⟨hm, ?_⟩, e⟩
    obtain l | l := le_or_gt n n₀
    · refine (S.le_comap_mkQ _ : S ≤ T) (Submodule.subset_span (Submodule.mem_iSup_of_mem ⟨n, by omega⟩ ⟨hm, show u m ∈ M' from ?_⟩))
      exact e ▸ M'.smul_mem b (span.le (Submodule.subset_span ⟨i, rfl⟩))
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 l.pos
    obtain ⟨c, hc, t⟩ := H _ l.le i b (by rwa [neg_add_eq_sub, ← map_nsmul])
    choose w hw e' using fun j => ih n n.lt_succ_self (c j) (by convert hc j using 2; simp only [form_deg, map_nsmul]; module)
    obtain ⟨j, t⟩ := t _ irr
    refine (T.sub_mem_iff_left (sum_mem (t := .univ) fun j _ => T.smul_mem (s j) (hw j).2)).1 (sat (r * j) ?_)
    convert T.zero_mem
    refine (bij _).injOn (N.smul_mem (X.pow_mem ha _) (sub_mem hm (sum_mem fun j _ => N.smul_mem' (hs j) (hw j).1 (succ_nsmul' ..).symm))) (zero_mem _) ?_
    simpa [e, show ∀ j, u (w j) = _ from e', pow_mul, mul_smul, sub_smul, Finset.sum_smul] using congr($t • v i)
  suffices ∀ g, ∀ m ∈ N.deg g, ∃ t : X.Form, t.val ∉ x.ideal ∧ t.val • S.mkQ m = 0 by
    induction m using N.induction with
    | mem g m hm => exact this g m hm
    | add m n p q =>
      obtain ⟨⟨s, ns, p⟩, t, nt, q⟩ := And.intro p q
      exact ⟨s * t, x.isPrime.mul_notMem ns nt, by rw [map_add, smul_add, Form.val_mul, mul_smul, mul_smul, q, smul_comm, p]; simp⟩
  intro g m hm
  obtain ⟨n, c, hc, nc⟩ := (p.ample x (-g)).exists
  obtain ⟨j, mem⟩ := null_quotient.1 null (u (c • m)) _ irr
  have hm := N.smul_mem' (X.pow_mem ha (r * j)) (N.smul_mem hc hm) (l := (r * j + n) • h) (by module)
  obtain ⟨w, ⟨hw, b, z⟩, e⟩ := M.mem_span_deg hv ((bij _).mapsTo hm) (by rwa [span, u.map_smulₛₗ, map_pow, pow_mul]) fun i => key i _
  obtain ⟨l, hl⟩ := b.2
  refine ⟨⟨h, a, ha⟩ ^ l * (⟨h, a, ha⟩ ^ (r * j) * ⟨_, c, hc⟩), x.isPrime.mul_notMem (mt (x.isPrime.mem_of_pow_mem _) na)
    (x.isPrime.mul_notMem (mt (x.isPrime.mem_of_pow_mem _) na) nc), ?_⟩
  simpa only [(bij _).injOn hw hm e, Submonoid.smul_def, ← hl, map_smul, Form.val_mul, Form.val_pow, mul_smul] using z

variable {σ : Type} [Finite σ] (S : X.System σ)

theorem System.affine (p : ∀ i, S.val i ∈ X.irr.radical) : S.map.Affine :=
  ⟨Ideal.map_le_iff_le_comap.2 <| (Fintype.prod_unique fun _ : Unit => Ideal.span (MvPolynomial.X '' .univ)).trans_le <|
    Ideal.span_le.2 <| Set.image_subset_iff.2 fun i _ =>
    show MvPolynomial.aeval S.val (.X i) ∈ X.irr.radical by simpa using p i⟩

theorem System.finite (p : X.Ample S.deg) : S.map.Finite := by
  refine ⟨fun x g => ?_⟩
  obtain ⟨i, n⟩ := (irr_le_radical_span S.form).1 S.irr_le x
  have m : MvPolynomial.X i ∈ (space k σ).deg (1 : ℤ) := MvPolynomial.isWeightedHomogeneous_X ..
  obtain ⟨r, h⟩ := (p x g).exists
  refine ⟨r • (1 : ℤ), (S.map.pt x).cone.nsmul_mem ⟨_, m, (S.map.mem_pt m).not.2 ?_⟩ r, ?_⟩
  · exact show MvPolynomial.aeval S.val (.X i) ∉ x.ideal by simpa using n
  · exact show g + (r • (1 : ℤ)) • S.deg ∈ x.cone by simpa using h

end

variable {k : Type} [Field k] {X Y : Variety k} [X.Projective] [Y.Projective] (f : Map Y X) [f.Linear] {y z : Y.Point}

@[simp] theorem Map.dim_pt [f.Finite] (y : Y.Point) : (f.pt y).dim = y.dim := (f.dim_pt_le y).eq_of_not_lt fun l => by
  obtain ⟨h, p, gen⟩ := X.exists_polarises_generated
  obtain ⟨a, ha, n⟩ := gen (f.pt y)
  obtain ⟨z, -, e, m, -⟩ := f.exists_zero (f.form ⟨h, a, ha⟩) (p.ample.comap_finite f) l
  exact n (e ▸ (f.mem_pt ha).2 m)

theorem Map.eq_of_pt_eq [f.Finite] (l : y ≤ z) (e : f.pt z = f.pt y) : z = y := f.dim_pt_eq_iff.1 (f.dim_pt y) z l e

theorem Map.finite_fibre [f.Finite] (x : X.Point) : (f.pt ⁻¹' {x}).Finite :=
  (finite_top_dim ((isClosed_Ici (a := x)).preimage f.continuous_pt) fun y l => (f.dim_pt y).ge.trans (Point.dim_anti l)).subset
    fun y (e : f.pt y = x) => ⟨e.ge, by rw [← e, f.dim_pt]⟩

theorem Map.dim_le_of_finite [f.Finite] : Y.dim ≤ X.dim := dim_le_iff.2 fun y => (f.dim_pt y).ge.trans (Point.dim_le _)

theorem Map.surjective_of_finite [f.Finite] [X.Integral] [Nonempty Y.Point] (h : X.dim ≤ Y.dim) : Surjective f.pt :=
  have ⟨y, e⟩ := Y.exists_dim_eq
  f.surjective_of_le fun x => ⟨y, (Point.eq_of_dim_le (generic_le (f.pt y)) (by simpa [e])).ge.trans (generic_le x)⟩

variable (X) in
theorem exists_noether [Nonempty X.Point] : ∃ S : X.System (Fin (X.dim + 1)), X.Polarises S.deg ∧ S.map.Affine ∧ Surjective S.map.pt := by
  obtain ⟨h, p, -⟩ := X.exists_polarises_generated
  obtain ⟨n, n0, S, e, m⟩ := p.ample.exists_system
  have := S.affine fun i => Ideal.le_radical (m i)
  exact ⟨S, e ▸ p.nsmul n0, this, S.map.surjective_of_finite (by simp [dim_space])⟩

end RamanujanBound.Variety
