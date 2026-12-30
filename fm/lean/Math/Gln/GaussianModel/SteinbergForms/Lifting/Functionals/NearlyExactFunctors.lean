import Gln.GaussianModel.SteinbergForms.Lifting.Functionals.SplittingFactors
import Gln.GaussianModel.SteinbergForms.Lifting.Functionals.HomogeneousLimit
import Gln.GaussianModel.SteinbergForms.Lifting.Statements

noncomputable section

namespace SteinbergForms.Lifting.Nets
open CategoryTheory Limits RamanujanBound Finset Degrees Koszul
open ObjectProperty (homMk)

variable {ι κ : Type} [Fintype κ] [DecidableEq κ] {n V W : ℕ}

section
variable {A : ℕ → Nets κ n} {C D : ℕ → LenCat ℚ} {e : ℕ → ℝ} {S : ∀ i, ι → (A i).Parts} {M N P : ∀ i, TorsCat (S i) (C i)} {u : ∀ i, M i ⟶ N i}
  {v : ∀ i, N i ⟶ P i} {Φ : ∀ i, TorsCat (S i) (C i) ⥤ D i} (h : ∀ i, IsNearlyExact W (Φ i))
include h

theorem Null.exacts (z : Null e fun i => (N i).obj) : Tiny e fun i => len ((Φ i).obj (N i)) := ((z.size W).mul W).of_le (by simp) fun i => (h i).len_le _

variable [∀ i, (Φ i).Additive]

omit h in
theorem map_comp_zero {A : Nets κ n} {S : ι → A.Parts} {C D : LenCat ℚ} (Φ : TorsCat S C ⥤ D) [Φ.Additive] {M N P : TorsCat S C} {u : M ⟶ N} {v : N ⟶ P}
    (z : u.hom ≫ v.hom = 0) : Φ.map u ≫ Φ.map v = 0 := by rw [← Φ.map_comp, show u ≫ v = 0 from ObjectProperty.hom_ext _ z, Φ.map_zero]

theorem Regular.exacts (p : Regular e fun i => (M i).obj) (q : Regular e fun i => (P i).obj) (s : ∀ i, Mod.IsShort (u i).hom (v i).hom) :
    Tiny e fun i => shortError ((Φ i).map (u i)) ((Φ i).map (v i)) :=
  (((p.defect W).add (q.defect W)).mul W).of_le (fun i => shortError_nonneg (map_comp_zero _ (s i).zero)) fun i => (h i).short (s i)

theorem NearIso.exacts (z : NearIso e fun i => (u i).hom) (r : Regular e fun i => (N i).obj) : Tiny e fun i => isoError ((Φ i).map (u i)) := by
  obtain ⟨K, I, Q, f, p, m, g, a, b, k, q, o⟩ := z.exists
  have x := (nearShort b).left r q.regular
  let f (i) : ⟨K i, ((M i).2.ext (a i).ext).1⟩ ⟶ M i := homMk (f i)
  let p (i) : M i ⟶ ⟨I i, ((M i).2.ext (a i).ext).2⟩ := homMk (p i)
  let m (i) : ⟨I i, ((M i).2.ext (a i).ext).2⟩ ⟶ N i := homMk (m i)
  let g (i) : N i ⟶ ⟨Q i, ((N i).2.ext (b i).ext).2⟩ := homMk (g i)
  refine ((Regular.exacts (u := f) (v := p) h k.regular x a).add (Regular.exacts (u := m) (v := g) h x q.regular b) |>.add
    ((Null.exacts (N := fun i => ⟨_, ((M i).2.ext (a i).ext).1⟩) h k).add (Null.exacts (N := fun i => ⟨_, ((N i).2.ext (b i).ext).2⟩) h q))).of_le (by simp) fun i => ?_
  grw [← show p i ≫ m i = u i from ObjectProperty.hom_ext _ (o i), Functor.map_comp, isoError_comp_le]
  simp only [isoError_eq, shortError]
  linarith [rank_le_src ((Φ i).map (f i)), rank_le_tgt ((Φ i).map (g i))]

theorem NearShort.exacts (z : NearShort e (fun i => (u i).hom) fun i => (v i).hom) (p : Regular e fun i => (M i).obj) (q : Regular e fun i => (P i).obj) :
    Tiny e fun i => shortError ((Φ i).map (u i)) ((Φ i).map (v i)) := by
  obtain ⟨K, I, f, x, y, g, k, a, b, c, d⟩ := z.exists
  let K (i) : TorsCat (S i) (C i) := ⟨K i, ((N i).2.ext (k i).ext).1⟩
  let I (i) : TorsCat (S i) (C i) := ⟨I i, ((N i).2.ext (k i).ext).2⟩
  let f (i) : M i ⟶ K i := homMk (f i)
  let x (i) : K i ⟶ N i := homMk (x i)
  let y (i) : N i ⟶ I i := homMk (y i)
  let g (i) : I i ⟶ P i := homMk (g i)
  refine ((Regular.exacts (u := x) (v := y) h (a.regular.1 p) (b.regular.2 q) k).add ((NearIso.exacts (u := f) h a (a.regular.1 p)).add
    (NearIso.exacts (u := g) h b q))).of_le (fun i => shortError_nonneg (map_comp_zero _ (z.zero i))) fun i => ?_
  simp only [← show f i ≫ x i = u i from ObjectProperty.hom_ext _ (c i), ← show y i ≫ g i = v i from ObjectProperty.hom_ext _ (d i), Functor.map_comp,
    isoError_eq, shortError]
  linarith [rank_sylvester ((Φ i).map (f i)) ((Φ i).map (x i)), rank_sylvester ((Φ i).map (y i)) ((Φ i).map (g i))]

theorem Regular.gap {P : ∀ i, ℕ → TorsCat (S i) (C i)} {d : ∀ i j, P i j ⟶ P i (j + 1)} (z : ∀ i j, (d i j).hom ≫ (d i (j + 1)).hom = 0)
    (r : ∀ j, Regular e fun i => (P i j).obj) (g : ∀ j a, Tiny e fun i => gap (X := fun j => (P i j).obj.obj a) (fun j => (d i j).hom.app a) j) (j) :
    Tiny e fun i => gap (fun j => (Φ i).map (d i j)) j := by
  have c := Regular.cokernels (P := fun i j => (P i j).obj) z r g
  let Q (j i) : TorsCat (S i) (C i) := ⟨_, (P i j).2.quot (cokernel.π (prev (X := fun j => (P i j).obj) (fun j => (d i j).hom) j))⟩
  let p (j i) : P i j ⟶ Q j i := homMk (cokernel.π _)
  let q (j i) : Q j i ⟶ P i (j + 1) := homMk (cokernel.desc _ _ (prev_comp (X := fun j => (P i j).obj) (z i) j))
  have s (j) := NearShort.exacts (u := q j) (v := p (j + 1)) h (c j).2 (c j).1 (c (j + 1)).1
  have t (j i) := shortError_spec (map_comp_zero (u := q j i) (v := p (j + 1) i) (Φ i) ((c j).2.zero i))
  have o (j i) := rank_sylvester ((Φ i).map (p j i)) ((Φ i).map (q j i))
  simp only [← Functor.map_comp, fun j i => show p j i ≫ q j i = d i j from ObjectProperty.hom_ext _ (cokernel.π_desc ..)] at o
  have x := NearIso.exacts (u := p 0) h (fun a => Tiny.zero.congr fun i => isoError_of_isIso ((cokernel.π (0 : (P i 0).obj ⟶ (P i 0).obj)).app a)) (c 0).1
  have w : ∀ j, Tiny e fun i => len ((Φ i).obj (Q j i)) - rank ((Φ i).map (p j i))
    | 0 => x.of_le
      (by simp [rank_le_tgt]) fun i => by rw [isoError_eq]; linarith [rank_le_src ((Φ i).map (p 0 i))]
    | j + 1 => (s j).of_le (by simp [rank_le_tgt]) fun i => by linarith [t j i]
  have y (j i) := gap_nonneg (d := fun j => (Φ i).map (d i j)) (fun j => map_comp_zero (Φ i) (z i j)) j
  obtain _ | j := j
  · exact ((s 0).add x).of_le (y 0) fun i => by rw [Lifting.gap, isoError_eq]; linarith [t 0 i, o 0 i, rank_le_tgt ((Φ i).map (p 0 i))]
  · exact (((s j).add (s (j + 1))).add (w j)).of_le (y _) fun i => by rw [Lifting.gap]; linarith [t j i, t (j + 1) i, o j i, o (j + 1) i]

end

theorem gap_map {B J : Type} [Ring B] [Algebra ℚ B] {A : Degrees B J} {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D] [SemiLength D]
    (N : A.Mod C) (F : C ⥤ D) [F.Additive] (a) (x : Fin n → B) (j) : gap ((N.map F).diff a x) j = gap (fun j => F.map (N.diff a x j)) j := by
  have l (j) (X : C) : len (F.obj (⨁ fun _ : Face n j => X)) = len (⨁ fun _ : Face n j => F.obj X) := len_congr (F.mapBiproduct _)
  have r (j) : rank ((N.map F).diff a x j) = rank (F.map (N.diff a x j)) := by simp only [Mod.diff, up_eq, ← rank_matrix_map, F.map_sum, F.map_zsmul]
  cases j <;> simp only [gap, l, r]

variable (ι κ n W) in
theorem IsNearlyExact.rank : ∃ V : ℕ, ∀ {A : Nets κ n} {S : ι → A.Parts} {C D : LenCat ℚ} {Φ : TorsCat S C ⥤ D} [Φ.Additive], IsNearlyExact W Φ →
    ∀ {M N : TorsCat S C} (u : M ⟶ N), len (kernel (Φ.map u)) ≤ V * (A.size V (kernel u.hom) + A.defect V M.obj + A.defect V N.obj) ∧
      len (cokernel (Φ.map u)) ≤ V * (A.size V (cokernel u.hom) + A.defect V M.obj + A.defect V N.obj) := by
  suffices ∃ V : ℕ, ∀ {A : Nets κ n} {S : ι → A.Parts} {C D : LenCat ℚ} {Φ : TorsCat S C ⥤ D} [Φ.Additive], IsNearlyExact W Φ →
      ∀ {M N P : TorsCat S C} (u : M ⟶ N) (v : N ⟶ P) (X Y : A.Mod C), u.hom ≫ v.hom = 0 → (∀ a, shortError (u.hom.app a) (v.hom.app a) = len (X.obj a)) →
        (Y = M.obj ∨ Y = P.obj) → shortError (Φ.map u) (Φ.map v) ≤ V * (A.size V X + A.defect V Y + A.defect V N.obj) by
    refine this.imp fun V l A S C D Φ _ h M N u => ?_
    let f : ⟨_, M.2.sub (kernel.ι u.hom)⟩ ⟶ M := homMk (kernel.ι _)
    let g : N ⟶ ⟨_, N.2.quot (cokernel.π u.hom)⟩ := homMk (cokernel.π _)
    have a := l h u g (kernel u.hom) _ (cokernel.condition _) (fun a => show shortError _ ((cokernel.π u.hom).app a) = _ by
      rw [shortError, rank_of_epi ((cokernel.π u.hom).app a), Mod.len_cokernel, Mod.len_kernel]; ring) (.inl rfl)
    have b := l h f u (cokernel u.hom) _ (kernel.condition _) (fun a => show shortError ((kernel.ι u.hom).app a) _ = _ by
      rw [shortError, rank_of_mono, Mod.len_cokernel, Mod.len_kernel]; ring) (.inr rfl)
    rw [len_kernel, len_cokernel]
    exact ⟨by linarith [shortError_spec (map_comp_zero (u := u) (v := g) Φ (cokernel.condition _))],
      by linarith [shortError_spec (map_comp_zero (u := f) (v := u) Φ (kernel.condition _))]⟩
  by_contra! h
  choose A S C D Φ _ h M N P u v X Y z x y l using h
  have o (i V) := And.intro ((A i).size_nonneg V (X i)) (And.intro ((A i).defect_nonneg V (Y i)) ((A i).defect_nonneg V (N i).obj))
  obtain ⟨p, q⟩ := Tiny.of_lt (d := fun i V => (A i).size V (X i) + (A i).defect V (Y i) + (A i).defect V (N i).obj) (fun i V => by linarith [o i V])
    (fun i => (((A i).size_mono _).add ((A i).defect_mono _)).add ((A i).defect_mono _)) l
  have a := regular_iff.2 fun V => (p V).of_le (o · V |>.2.1) fun i => by linarith [o i V]
  have b := regular_iff.2 fun V => (p V).of_le (o · V |>.2.2) fun i => by linarith [o i V]
  have s : NearShort _ _ _ := ⟨z, fun a => (exists_window a).elim fun V m => (p V).of_le (by simp [x]) fun i => by
    linarith [o i V, x i a, (A i).len_le_size (X i) m]⟩
  have c : Regular _ fun i => (M i).obj := fun d k => (((a d k).add (b d k)).add (.sum (S := univ) fun (I : Finset (Fin n)) _ => s.small (d + Pi.single k #I))).of_le
    (fun i => Mod.homology_nonneg _ ((A i).isChain d k)) fun i => by
      obtain e | e := y i <;> rw [e]
      · exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (Mod.homology_nonneg _ ((A i).isChain d k))) (sum_nonneg (by simp [x]))
      · linarith [(Mod.homology_short ((A i).isChain d k) (z i)).1]
  exact q (s.exacts h c (s.right c b))

variable {A : Nets κ n} {S : ι → A.Parts} {C D E : LenCat ℚ} {ν : Sides ι κ} {Φ : TorsCat S C ⥤ D}

def Chains (W : ℕ) (Φ : TorsCat S C ⥤ D) : Prop := ∀ k (N P : ℕ → TorsCat S C) (u : ∀ j, P j ⟶ N j) (v : ∀ j, N j ⟶ N (j + 1)),
  (∀ j < k, Mod.IsShort (u j).hom (v j).hom) →
    ∑ j ∈ range k, shortError (Φ.map (u j)) (Φ.map (v j)) ≤ W * (A.defect W (N k).obj + ∑ j ∈ range k, A.defect W (P j).obj)

theorem IsTower.mono (h : IsTower ν V Φ) (l : V ≤ W) : IsTower ν W Φ :=
  ⟨⟨fun N => (h.len_le N).trans (size_le l _), fun {M _ P _ _} s => (h.short s).trans (by linarith [defect_le l M.obj, defect_le l P.obj])⟩,
    fun k => (h.side k).trans (defect_le l _)⟩

theorem IsTower.map (h : IsTower ν W Φ) (F : E ⥤ C) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] [Scales F 1] :
    IsTower ν W (TorsCat.map S F ⋙ Φ) where
  len_le N := (h.len_le ⟨_, N.2.map F⟩).trans (by simp [size_map])
  short {M _ P u v} s := (h.short (M := ⟨_, M.2.map F⟩) (P := ⟨_, P.2.map F⟩) (u := (TorsCat.map S F).map u) (v := (TorsCat.map S F).map v) (s.map F)).trans
    (by simp [defect_map])
  side {N _} k := by simpa [defect_map, len_obj F] using! h.side (N := ⟨_, N.2.map F⟩) fun i => kills_map (k i) F

theorem _root_.SteinbergForms.Lifting.IsSections.tower {R : A.Parts} {ν K ρ} (h : IsSections (C := C) R ν V K ρ) (l : V ≤ W) (o : K ≤ W) :
    ∃ (D : LenCat ℚ) (Φ : TorsCat (fun _ : Unit => R) C ⥤ D), Φ.Additive ∧ IsTower (fun p => ν (p ())) W Φ ∧ Chains W Φ := by
  let T : ObjectProperty (A.Mod C) := Tors fun _ : Unit => R
  have : SteinbergRankThree.Bundles.Curves.HasSums fun N : A.Mod C => N.Torsion R.ϖ :=
    ⟨fun p q => ⟨BinaryBiproduct.bicone _ _, biprod.total, T.prop_biprod (fun _ => p) (fun _ => q) ()⟩⟩
  obtain ⟨D, Φ, _, r⟩ := ρ.realise
  let Ψ := ObjectProperty.ιOfLE (P := T) (fun _ t => t ()) ⋙ Φ
  replace r {X Y} (f : X ⟶ Y) : rank (Ψ.map f) = ρ.rk f.hom := r _
  have e (X) : len (Ψ.obj X) = ρ.size X.obj := by rw [← rank_id, ← Ψ.map_id]; exact r _
  have d (N : A.Mod C) : K * A.defect V N ≤ W * A.defect W N := mul_le_mul o (A.defect_mono N l) (defect_nonneg ..) W.cast_nonneg
  refine ⟨D, Ψ, ⟨Φ.map_add (f := homMk _) (g := homMk _)⟩, ⟨⟨fun N => (e N).trans_le ((h.size_le (N.2 ())).trans
    (mul_le_mul o (A.size_mono _ l) (size_nonneg ..) W.cast_nonneg)), fun {M N P u v} s => ?_⟩, fun {N _} k => e N ▸ (h.side (N.2 ()) (k ())).trans (d _)⟩,
    fun k N P u v s => ?_⟩ <;> simp only [shortError, e, r]
  · have := h.chain (k := 1) (N := fun | 0 => N.obj | _ + 1 => P.obj) (P := fun _ => M.obj) (u := fun | 0 => u.hom | _ + 1 => 0)
      (v := fun | 0 => v.hom | _ + 1 => 0) (N.2 ()) fun | 0, _ => s
    simp only [sum_range_one] at this
    linarith [d M.obj, d P.obj]
  · refine le_of_eq_of_le (sum_congr rfl fun _ _ => by ring) ((h.chain (N := fun j => (N j).obj) ((N 0).2 ()) s).trans ?_)
    simp only [mul_add, mul_sum (range k)]; exact add_le_add (d _) (sum_le_sum fun _ _ => d _)

open Classical in
def extend (F : TorsCat S C → ℝ) (N : A.Mod C) : ℝ := if t : Tors S N then F ⟨N, t⟩ else 0

omit [Fintype κ] in
theorem extend_eq {F : TorsCat S C → ℝ} {N : A.Mod C} (t : Tors S N) : extend F N = F ⟨N, t⟩ := by simp [extend, t]

omit [Fintype κ] in
theorem copies_extend {D : Type*} [Category* D] [Abelian D] (Φ : TorsCat S C ⥤ D) [Φ.Additive] {F : D → ℝ}
    (h : ∀ {X Y} (p : ℕ), (X ≅ ⨁ fun _ : Fin p => Y) → F X = p * F Y) : Copies S (extend fun N => F (Φ.obj N)) := fun {M N} p t e => by
  rw [extend_eq t, extend_eq ((t.sum p).sub e.hom)]
  exact h p (Φ.mapIso ((Tors S).isoMk (e ≪≫ ((Tors S).ι.mapBiproduct fun _ : Fin p => ⟨N, t⟩).symm)) ≪≫ Φ.mapBiproduct fun _ : Fin p => ⟨N, t⟩)

theorem IsTower.valid [Φ.Additive] (h : IsTower ν W Φ) : Valid S ν W (extend fun N => len (Φ.obj N)) where
  abs_le {N} t := by simpa [extend_eq t, abs_of_nonneg] using h.len_le ⟨N, t⟩
  side {N _} t k := by simpa [extend_eq t] using h.side (N := ⟨N, t⟩) k
  ext {M N P} t e := by
    obtain ⟨a, b⟩ := t.ext e
    obtain ⟨u, v, s⟩ : ∃ (u : (⟨M, a⟩ : TorsCat S C) ⟶ ⟨N, t⟩) (v : (⟨N, t⟩ : TorsCat S C) ⟶ ⟨P, b⟩), Mod.IsShort u.hom v.hom :=
      let ⟨u, v, s⟩ := e; ⟨homMk u, homMk v, s⟩
    rw [extend_eq t, extend_eq a, extend_eq b, _root_.abs_le]
    constructor <;> linarith [h.short s, shortError_spec (map_comp_zero Φ s.zero)]

end SteinbergForms.Lifting.Nets
