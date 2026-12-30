import Gln.GaussianModel.SteinbergRankThree.Frames.BaseChange.Defs
import Gln.GaussianModel.SteinbergRankThree.Frames.BaseChange.FunctionFieldSurface
import Gln.GaussianModel.SteinbergRankThree.Shimura.DecompositionGroups.ArtinPullback
noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Surface

variable [Datum] {Z Z' : Flow} {K K' : Lin} [Tensor K] [Complete K] [Tensor K'] [Complete K'] {W : Weil Z} {σ : Action Z K} {f : Z' →ₜ* Z}
  {onto : Function.Surjective f} {pos : ∀ z, Z.pos (f z) = Z'.pos z}

def Weil.under : (W.comap f onto pos).pairs →ₜ* W.pairs where
  toFun φ := ⟨(f φ.1.1, φ.1.2), W.mem_pairs.2 ((W.comap f onto pos).mem_pairs.1 φ.2)⟩
  map_one' := Subtype.ext (Prod.ext (map_one f) rfl)
  map_mul' _ _ := Subtype.ext (Prod.ext (map_mul f ..) rfl)
  continuous_toFun := (((map_continuous f).prodMap continuous_id).comp continuous_subtype_val).subtype_mk _

@[simp] theorem Weil.coe_under (φ : (W.comap f onto pos).pairs) : (under φ).1 = (f φ.1.1, φ.1.2) := rfl

theorem Weil.scaling_under (φ : (W.comap f onto pos).pairs) : scaling (under φ).1 = scaling φ.1 := Scaling.ext (congrArg Real.exp (pos _)) rfl

theorem Model.exists_extends (𝓜 : Model W σ) [IsRich K'] (j : SitedFieldEmbedding K K') (f : Z' →ₜ* Z) (onto pos) (σ' : Action Z' K')
    (h : ∀ {ι : Type} [Finite ι] (z) (X : K.Sub ι), σ' z (j X) = j (σ (f z) X)) :
    ∃ 𝓜' : Model (W.comap f onto pos) σ', Nonempty (𝓜.Extends 𝓜' j f) := by
  obtain ⟨N, _, _, _, S, e, i, v, pt, inj, fr, const, frames, generic, top, comm⟩ :=
    𝓜.v.exists_extend 𝓜.frames_eq 𝓜.field_eq ((𝓜.const.transfer j).restrict 𝓜.const_eq.le)
  replace comm {ι : Type} [Finite ι] (X : K.Sub ι) : e.emb (𝓜.const X) = i (j X) :=
    (comm (𝓜.const_eq.ge (𝓜.const.range_self X))).trans (congrArg _ (𝓜.const.transfer_apply j))
  have ker {T} (m : T ∈ 𝓜.S.frames) (ψ) : (e.frame T).K v.pt ψ = e.emb (T.K 𝓜.v.pt ψ) := generic ▸ e.K_eq m _ ψ
  have mem {T} (φ) (m : T ∈ 𝓜.S.frames) := 𝓜.v.subset ((𝓜.sym φ).mem (𝓜.frames_eq.ge m))
  have gen {p : N.Sub Unit → Prop} (k : ∀ X, p (e.emb X)) (q : v.frames × Profile 𝔾) : p (q.1.1.K v.pt q.2) := by
    obtain ⟨T, m, r⟩ := fr.le (v.subset q.1.2); rw [← r, ker m]; exact k _
  have (φ : (W.comap f onto pos).pairs) : ∃ (s : v.toGround.Hom v.toGround (scaling φ.1)) (ρ : SitedFieldEmbedding N N),
      (∀ T, s.frame (e.frame T) = e.frame ((𝓜.sym (Weil.under φ)).frame T)) ∧
      (∀ {ι : Type} [Finite ι] {X : N.Sub ι}, v.const X → ρ X = s.emb X) ∧ (∀ {ι : Type} [Finite ι] (X : K'.Sub ι), ρ (i X) = i (σ' φ.1.1 X)) ∧
        ∀ T ∈ v.frames, ∀ ψ, ρ (T.K v.pt ψ) = (s.frame T).K v.pt ((scaling φ.1).app ψ) := by
    rw [← Weil.scaling_under]
    let g := (e.toHom 𝓜.v.toGround).codRestrict v.toGround ((PartialFieldEmb.range_le _).2 fun _ _ _ c => by
      obtain ⟨X, -, rfl⟩ := 𝓜.const_eq.le c; exact const.ge ⟨_, trivial, (comm X).symm⟩) (by rw [frames, fr, 𝓜.frames_eq]; rfl)
    obtain ⟨s, a, b⟩ := e.exists_lift (F' := v.toGround) inj (by rw [frames, fr, 𝓜.frames_eq]) (g.comp (𝓜.sym (Weil.under φ)) le_rfl (one_mul _).symm)
      ((i.transfer (i.comp (σ' φ.1.1))).restrict const.le) ((PartialFieldEmb.range_le _).2 fun _ _ _ _ => const.ge (i.range_self _)) fun _ c => by
        obtain ⟨X, -, rfl⟩ := 𝓜.const_eq.le c
        change i.transfer (i.comp (σ' φ.1.1)) (e.emb (𝓜.const X)) = e.emb ((𝓜.sym _).emb (𝓜.const X))
        rw [𝓜.sym_emb _ (X := 𝓜.const X) c]; simp [comm, h, 𝓜.act_const]
    obtain ⟨ρ, c, k⟩ := v.exists_hom v s
    exact ⟨s, ρ.after (.id _) fun _ _ _ => top.ge trivial, b, c,
      fun X => (c (const.ge (i.range_self X))).trans (congr($a (i X)).trans (i.transfer_apply (X := X) (i.comp (σ' φ.1.1)))), k⟩
  choose sym ρ frame emb new kernel using this
  have old (φ) {ι : Type} [Finite ι] (X : 𝓜.Fn.Sub ι) : ρ φ (e.emb X) = e.emb (𝓜.act (Weil.under φ) X) := by
    refine SitedFieldEmbedding.ext_adjoin ((ρ φ).comp e.emb) (e.emb.comp (𝓜.act _)) (fun _ c => ?_) (fun ⟨⟨T, n⟩, ψ⟩ => ?_) (𝓜.field_eq.ge trivial)
    · obtain ⟨X, -, rfl⟩ := 𝓜.const_eq.le c; simp [comm, new, h, 𝓜.act_const]
    have m := 𝓜.v.subset n
    change ρ φ (e.emb _) = e.emb (𝓜.act _ _)
    rw [← ker m, kernel φ _ (frames.ge (e.mem m)), frame, ker (mem _ m), 𝓜.act_K _ m, ← Weil.scaling_under]
  let act : Action (W.comap f onto pos).pairs N := ⟨ρ,
    fun _ => SitedFieldEmbedding.ext_adjoin (ρ 1) (.id _) (fun _ c => by obtain ⟨X, -, rfl⟩ := const.le c; simp [new])
      (gen (p := fun X => ρ 1 X = X) (by simp [old])) (top.ge trivial),
    fun a b _ => SitedFieldEmbedding.ext_adjoin (ρ (a * b)) ((ρ b).comp (ρ a)) (fun _ c => by obtain ⟨X, -, rfl⟩ := const.le c; simp [new, σ'.mul_apply])
      (gen (p := fun X => ρ (a * b) X = ρ b (ρ a X)) (by simp [old, 𝓜.act.mul_apply])) (top.ge trivial),
    fun _ => SitedFieldEmbedding.continuous_adjoin ρ (fun _ c => by
      obtain ⟨X, -, rfl⟩ := const.le c
      exact (i.continuous.comp ((σ'.continuous X).comp continuous_subtype_val.fst)).congr fun φ => (new φ X).symm)
      (gen (p := fun X => Continuous (ρ · X)) fun X => (e.emb.continuous.comp ((𝓜.act.continuous X).comp (map_continuous Weil.under))).congr
        fun φ => (old φ X).symm) (top.ge trivial)⟩
  refine ⟨{
    Fn := N, const := i, act, P := 𝓜.P, S, v, sym, const_eq := const, frames_eq := frames, field_eq := top, cm := e.pt.comp 𝓜.cm
    swaps := (Nullstellensatz.Constants.swaps_baseConstants v.rich.swaps).mono const.le (top.ge.trans v.field_le_overfield_const)
    act_const φ := new φ
    sym_emb φ _ c := (emb φ c).symm
    act_K φ m := kernel φ _ (frames.ge m)
    rational y _ n ψ := ?_
    dense_G y := e.tendsto_generic.frequently ((𝓜.dense_G y).mono fun _ ⟨g, r⟩ => ⟨g, r ▸ e.pt.map_smul ..⟩)
    act_translate {g φ} t _ _ X := ?_
    act_cm {_ y y'} φ n k ψ := ?_ },
    ⟨⟨e, fr, (show id = ⇑e.pt from (funext pt).symm) ▸ Function.bijective_id, generic.symm, fun _ => rfl, comm,
      fun {φ φ'} r _ _ X => (Subtype.ext r : φ = Weil.under φ') ▸ (old φ' X).symm⟩⟩⟩
  · refine PartialFieldEmb.ext_adjoin ((ρ φ).toPartialFieldEmb _) (v.act g) (fun _ c => .trans ?_ (v.act_const g c).symm)
      (fun ⟨⟨_, n⟩, ψ⟩ => .trans ?_ (v.act_K g n ψ).symm) (top.ge trivial)
    · obtain ⟨X, -, rfl⟩ := const.le c; simp [new, t]
    obtain ⟨T, m, rfl⟩ := fr.le (v.subset n)
    change ρ φ _ = _
    rw [Frame.K_smul, ker m, ker m, old, 𝓜.act_translate (g := g) (by simp [t]), 𝓜.v.act_K g (𝓜.frames_eq.ge m), T.K_smul]
  · obtain ⟨T, m, rfl⟩ := fr.le (v.subset n)
    obtain ⟨X, -, r⟩ := 𝓜.const_eq.le (𝓜.rational y T (𝓜.frames_eq.ge m) ψ)
    exact const.ge ⟨j X, trivial, (comm X).symm.trans ((congrArg _ r).trans (e.K_eq m _ ψ).symm)⟩
  obtain ⟨T, m, rfl⟩ := fr.le n
  change ρ φ ((e.frame T).K (e.pt _) ψ) = Frame.K _ (e.pt _) _
  rw [frame, e.K_eq m, e.K_eq (mem _ m), old, 𝓜.act_cm (y' := y') (Weil.under φ) m k, ← Weil.scaling_under]

end SteinbergRankThree
