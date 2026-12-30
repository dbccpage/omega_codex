import Gln.GaussianModel.Ramanujan.Laminations.Product.Symbols
import Gln.GaussianModel.Ramanujan.Laminations.Product.Labels
import Gln.GaussianModel.Ramanujan.Cycles.Defs
import Gln.GaussianModel.Ramanujan.Variety.Lefschetz.Main
import Gln.GaussianModel.Ramanujan.Variety.Lefschetz.Product
import Gln.GaussianModel.Ramanujan.Variety.Dimension.Constructions

namespace RamanujanBound.Variety.Covering

variable {k : Type} [Field k] {X Y : Variety k} {Γ Δ : Type} [Group Γ] [Group Δ] {C : X.Covering Γ} {Ω Ω' : Type} [MeasurableSpace Ω]
  [MeasurableSpace Ω'] (𝒞 : Colours Ω) {𝒟 : Colours Ω'} [MulAction Γ Ω] [𝒞.Invariant Γ] [MulAction Δ Ω'] [𝒟.Invariant Δ]

theorem Hom.small [h : C.Small] {D : Y.Covering Γ} (f : D.Hom C) : D.Small where
  out y γ := by
    obtain ⟨T, a⟩ := h.out (f.pt y) γ
    have z {x δ} (m : (f.pt x, δ) ∈ T.pts) := f.mem_Z.2 (T.mem_Z m)
    exact ⟨⟨(T.comap f.toMap).pts, z, (T.comap f.toMap).closed, fun m l => f.move_eq (z m) l ▸ T.spec m (f.pt_mono l), T.unique⟩,
      fun x m l δ e => a _ (f.mem_Z.1 m) (f.pt_mono l) δ (f.move_eq m l ▸ e)⟩

private theorem not_torsion [X.Integral] {f : Map Y X} (h : Function.Surjective f.pt) (s : X.Form) (n : s.val ∉ X.torsion X.A) :
    f.ring s.val ∉ Y.torsion Y.A := fun t => by
  obtain ⟨y, e⟩ := h X.generic
  obtain ⟨u, hu, z⟩ := mem_torsion_iff_forms.1 t y
  rw [← X.generic_ideal, ← e, f.mem_pt s.mem] at n
  exact (y.isPrime.mem_or_mem_of_mul_eq_zero z).elim hu n

theorem IsLamination.of_hom [L : C.IsLamination 𝒞] [Y.Projective] [Y.Integral] {D : Y.Covering Γ} (f : D.Hom C) [l : f.Linear]
    (h : Function.Surjective f.pt) : D.IsLamination 𝒞 := by
  obtain ⟨_, _, w, _, entropy, large⟩ := L
  have z : Y.zeros (C.I.map f.ring) = D.Z := Set.ext fun _ => f.le_pt.symm.trans f.mem_Z.symm
  obtain ⟨n, le⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (zeros_subset_iff.1 z.ge) (IsNoetherian.noetherian _)
  let a : D.Arrow C := ⟨f.toMap, .id _, n, le, f.move_eq⟩
  have : a.Linear := l
  exact ⟨‹_›, ‹_›, (w.comap f.toMap h).of_zeros_eq z, f.small, entropy, fun F _ =>
    (large F).imp fun _ e => ⟨e.1, fun F l => (e.2 F l).map (·.back a (fun _ => rfl) (not_torsion h))⟩⟩

variable (C) in
theorem IsLamination.comap [C.IsLamination 𝒞] [Y.Projective] [Y.Integral] (f : Map Y X) [f.Linear] (h : Function.Surjective f.pt) :
    (C.comap f).IsLamination 𝒞 := .of_hom 𝒞 (C.hom f) h

instance IsLamination.prod [IsAlgClosed k] {C' : Y.Covering Δ} [L : C.IsLamination 𝒞] [L' : C'.IsLamination 𝒟] :
    ((C.comap (X.fst Y)).inf (C'.comap (X.snd Y))).IsLamination (𝒞.prod 𝒟) := by
  obtain ⟨⟨_, _, w, _, _, large⟩, _, _, w', _, _, large'⟩ := And.intro L L'
  refine ⟨inferInstance, inferInstance, w.prod w', inferInstance, inferInstance, fun F _ => ?_⟩
  obtain ⟨F₁, ⟨j⟩, h⟩ := large F
  have := IsHard.map j.toEmb
  obtain ⟨F₂, l, h'⟩ := large' F₁
  refine ⟨F₂, le_trans ⟨j⟩ l, fun F m => ?_⟩
  obtain ⟨⟨L⟩, ⟨L'⟩⟩ := And.intro (h F (le_trans l m)) (h' F m)
  set P := (C.comap (X.fst Y)).inf (C'.comap (X.snd Y))
  let f : P.Arrow C := ⟨X.fst Y, .fst .., 1, (C.arrow _).pow_le.trans le_sup_left, fun _ _ => rfl⟩
  let f' : P.Arrow C' := ⟨X.snd Y, .snd .., 1, (C'.arrow _).pow_le.trans le_sup_right, fun _ _ => rfl⟩
  have : f.Linear := (inferInstance : (X.fst Y).Linear)
  have : f'.Linear := (inferInstance : (X.snd Y).Linear)
  have ne {s t} (a : s.val ∉ X.torsion X.A) (b : t.val ∉ Y.torsion Y.A) : (f.form s * f'.form t).val ∉ (X.prod Y).torsion (X.prod Y).A :=
    Ideal.IsPrime.mul_notMem inferInstance (not_torsion (fun x => (X.exists_pt_prod Y x Y.generic).imp fun _ => And.left) s a)
      (not_torsion (fun y => (X.exists_pt_prod Y X.generic y).imp fun _ => And.right) t b)
  exact ⟨{
    toCoordinates := L.toCoordinates.prod f f' (fun _ => rfl) (fun _ => rfl) L'.toCoordinates
    c := f.form L.c * f'.form L'.c
    c' := f.form L.c' * f'.form L'.c'
    frameDeg := f.deg L.frameDeg + f'.deg L'.frameDeg
    c_ne := ne L.c_ne L'.c_ne
    c'_ne := ne L.c'_ne L'.c'_ne
    symbols ι D o := let ⟨S⟩ := L.symbols ι D o; let ⟨S'⟩ := L'.symbols ι _ S.lies; S.prod f f' _ _ S'
    label ι D o := by
      obtain ⟨M, e⟩ := L.label ι D o
      obtain ⟨M', e'⟩ := L'.label ι _ M.lies
      exact e ▸ e' ▸ M.prod M' f f' (fun _ => rfl) fun _ => rfl }⟩

end RamanujanBound.Variety.Covering
