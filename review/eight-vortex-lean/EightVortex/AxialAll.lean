import EightVortex.AxialCount
import EightVortex.AxialData00
import EightVortex.AxialData01
import EightVortex.AxialData02
import EightVortex.AxialData03
import EightVortex.AxialData04
import EightVortex.AxialData05
import EightVortex.AxialData06
import EightVortex.AxialData07
import EightVortex.AxialData08
import EightVortex.AxialData09
import EightVortex.AxialData10
import EightVortex.AxialData11
import EightVortex.AxialData12
import EightVortex.AxialData13
import EightVortex.AxialData14
import EightVortex.AxialData15
import EightVortex.AxialData16
import EightVortex.AxialData17
import EightVortex.AxialData18
import EightVortex.AxialData19
import EightVortex.AxialData20
import EightVortex.AxialData21
import EightVortex.AxialData22
import EightVortex.AxialData23
import EightVortex.AxialData24
import EightVortex.AxialData25
import EightVortex.AxialData26
import EightVortex.AxialData27
import EightVortex.AxialData28
import EightVortex.AxialData29
import EightVortex.AxialData30
import EightVortex.AxialData31
import EightVortex.AxialData32
import EightVortex.AxialData33
import EightVortex.AxialData34
import EightVortex.AxialData35
import EightVortex.AxialData36
import EightVortex.AxialData37
import EightVortex.AxialData38
import EightVortex.AxialData39
import EightVortex.AxialData40
import EightVortex.AxialData41
import EightVortex.AxialData42
import EightVortex.AxialData43
import EightVortex.AxialData44
import EightVortex.AxialData45
import EightVortex.AxialData46
import EightVortex.AxialData47
import EightVortex.AxialData48
import EightVortex.AxialData49
import EightVortex.AxialData50
import EightVortex.AxialData51
import EightVortex.AxialData52
import EightVortex.AxialData53
import EightVortex.AxialData54
import EightVortex.AxialData55
import EightVortex.AxialData56
import EightVortex.AxialData57
import EightVortex.AxialData58
import EightVortex.AxialData59
import EightVortex.AxialData60
noncomputable section
open scoped BigOperators
namespace EightVortex.Axial
open Chart Witnesses

set_option maxRecDepth 64000
set_option maxHeartbeats 32000000

private def group00 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert0,verified0⟩, ⟨cert1,verified1⟩, ⟨cert2,verified2⟩, ⟨cert3,verified3⟩, ⟨cert4,verified4⟩, ⟨cert5,verified5⟩, ⟨cert6,verified6⟩, ⟨cert7,verified7⟩]

private def group01 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert8,verified8⟩, ⟨cert9,verified9⟩, ⟨cert10,verified10⟩, ⟨cert11,verified11⟩, ⟨cert12,verified12⟩, ⟨cert13,verified13⟩, ⟨cert14,verified14⟩, ⟨cert15,verified15⟩]

private def group02 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert16,verified16⟩, ⟨cert17,verified17⟩, ⟨cert18,verified18⟩, ⟨cert19,verified19⟩, ⟨cert20,verified20⟩, ⟨cert21,verified21⟩, ⟨cert22,verified22⟩, ⟨cert23,verified23⟩]

private def group03 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert24,verified24⟩, ⟨cert25,verified25⟩, ⟨cert26,verified26⟩, ⟨cert27,verified27⟩, ⟨cert28,verified28⟩, ⟨cert29,verified29⟩, ⟨cert30,verified30⟩, ⟨cert31,verified31⟩]

private def group04 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert32,verified32⟩, ⟨cert33,verified33⟩, ⟨cert34,verified34⟩, ⟨cert35,verified35⟩, ⟨cert36,verified36⟩, ⟨cert37,verified37⟩, ⟨cert38,verified38⟩, ⟨cert39,verified39⟩]

private def group05 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert40,verified40⟩, ⟨cert41,verified41⟩, ⟨cert42,verified42⟩, ⟨cert43,verified43⟩, ⟨cert44,verified44⟩, ⟨cert45,verified45⟩, ⟨cert46,verified46⟩, ⟨cert47,verified47⟩]

private def group06 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert48,verified48⟩, ⟨cert49,verified49⟩, ⟨cert50,verified50⟩, ⟨cert51,verified51⟩, ⟨cert52,verified52⟩, ⟨cert53,verified53⟩, ⟨cert54,verified54⟩, ⟨cert55,verified55⟩]

private def group07 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert56,verified56⟩, ⟨cert57,verified57⟩, ⟨cert58,verified58⟩, ⟨cert59,verified59⟩, ⟨cert60,verified60⟩, ⟨cert61,verified61⟩, ⟨cert62,verified62⟩, ⟨cert63,verified63⟩]

private def group08 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert64,verified64⟩, ⟨cert65,verified65⟩, ⟨cert66,verified66⟩, ⟨cert67,verified67⟩, ⟨cert68,verified68⟩, ⟨cert69,verified69⟩, ⟨cert70,verified70⟩, ⟨cert71,verified71⟩]

private def group09 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert72,verified72⟩, ⟨cert73,verified73⟩, ⟨cert74,verified74⟩, ⟨cert75,verified75⟩, ⟨cert76,verified76⟩, ⟨cert77,verified77⟩, ⟨cert78,verified78⟩, ⟨cert79,verified79⟩]

private def group10 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert80,verified80⟩, ⟨cert81,verified81⟩, ⟨cert82,verified82⟩, ⟨cert83,verified83⟩, ⟨cert84,verified84⟩, ⟨cert85,verified85⟩, ⟨cert86,verified86⟩, ⟨cert87,verified87⟩]

private def group11 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert88,verified88⟩, ⟨cert89,verified89⟩, ⟨cert90,verified90⟩, ⟨cert91,verified91⟩, ⟨cert92,verified92⟩, ⟨cert93,verified93⟩, ⟨cert94,verified94⟩, ⟨cert95,verified95⟩]

private def group12 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert96,verified96⟩, ⟨cert97,verified97⟩, ⟨cert98,verified98⟩, ⟨cert99,verified99⟩, ⟨cert100,verified100⟩, ⟨cert101,verified101⟩, ⟨cert102,verified102⟩, ⟨cert103,verified103⟩]

private def group13 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert104,verified104⟩, ⟨cert105,verified105⟩, ⟨cert106,verified106⟩, ⟨cert107,verified107⟩, ⟨cert108,verified108⟩, ⟨cert109,verified109⟩, ⟨cert110,verified110⟩, ⟨cert111,verified111⟩]

private def group14 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert112,verified112⟩, ⟨cert113,verified113⟩, ⟨cert114,verified114⟩, ⟨cert115,verified115⟩, ⟨cert116,verified116⟩, ⟨cert117,verified117⟩, ⟨cert118,verified118⟩, ⟨cert119,verified119⟩]

private def group15 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert120,verified120⟩, ⟨cert121,verified121⟩, ⟨cert122,verified122⟩, ⟨cert123,verified123⟩, ⟨cert124,verified124⟩, ⟨cert125,verified125⟩, ⟨cert126,verified126⟩, ⟨cert127,verified127⟩]

private def group16 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert128,verified128⟩, ⟨cert129,verified129⟩, ⟨cert130,verified130⟩, ⟨cert131,verified131⟩, ⟨cert132,verified132⟩, ⟨cert133,verified133⟩, ⟨cert134,verified134⟩, ⟨cert135,verified135⟩]

private def group17 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert136,verified136⟩, ⟨cert137,verified137⟩, ⟨cert138,verified138⟩, ⟨cert139,verified139⟩, ⟨cert140,verified140⟩, ⟨cert141,verified141⟩, ⟨cert142,verified142⟩, ⟨cert143,verified143⟩]

private def group18 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert144,verified144⟩, ⟨cert145,verified145⟩, ⟨cert146,verified146⟩, ⟨cert147,verified147⟩, ⟨cert148,verified148⟩, ⟨cert149,verified149⟩, ⟨cert150,verified150⟩, ⟨cert151,verified151⟩]

private def group19 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert152,verified152⟩, ⟨cert153,verified153⟩, ⟨cert154,verified154⟩, ⟨cert155,verified155⟩, ⟨cert156,verified156⟩, ⟨cert157,verified157⟩, ⟨cert158,verified158⟩, ⟨cert159,verified159⟩]

private def group20 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert160,verified160⟩, ⟨cert161,verified161⟩, ⟨cert162,verified162⟩, ⟨cert163,verified163⟩, ⟨cert164,verified164⟩, ⟨cert165,verified165⟩, ⟨cert166,verified166⟩, ⟨cert167,verified167⟩]

private def group21 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert168,verified168⟩, ⟨cert169,verified169⟩, ⟨cert170,verified170⟩, ⟨cert171,verified171⟩, ⟨cert172,verified172⟩, ⟨cert173,verified173⟩, ⟨cert174,verified174⟩, ⟨cert175,verified175⟩]

private def group22 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert176,verified176⟩, ⟨cert177,verified177⟩, ⟨cert178,verified178⟩, ⟨cert179,verified179⟩, ⟨cert180,verified180⟩, ⟨cert181,verified181⟩, ⟨cert182,verified182⟩, ⟨cert183,verified183⟩]

private def group23 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert184,verified184⟩, ⟨cert185,verified185⟩, ⟨cert186,verified186⟩, ⟨cert187,verified187⟩, ⟨cert188,verified188⟩, ⟨cert189,verified189⟩, ⟨cert190,verified190⟩, ⟨cert191,verified191⟩]

private def group24 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert192,verified192⟩, ⟨cert193,verified193⟩, ⟨cert194,verified194⟩, ⟨cert195,verified195⟩, ⟨cert196,verified196⟩, ⟨cert197,verified197⟩, ⟨cert198,verified198⟩, ⟨cert199,verified199⟩]

private def group25 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert200,verified200⟩, ⟨cert201,verified201⟩, ⟨cert202,verified202⟩, ⟨cert203,verified203⟩, ⟨cert204,verified204⟩, ⟨cert205,verified205⟩, ⟨cert206,verified206⟩, ⟨cert207,verified207⟩]

private def group26 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert208,verified208⟩, ⟨cert209,verified209⟩, ⟨cert210,verified210⟩, ⟨cert211,verified211⟩, ⟨cert212,verified212⟩, ⟨cert213,verified213⟩, ⟨cert214,verified214⟩, ⟨cert215,verified215⟩]

private def group27 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert216,verified216⟩, ⟨cert217,verified217⟩, ⟨cert218,verified218⟩, ⟨cert219,verified219⟩, ⟨cert220,verified220⟩, ⟨cert221,verified221⟩, ⟨cert222,verified222⟩, ⟨cert223,verified223⟩]

private def group28 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert224,verified224⟩, ⟨cert225,verified225⟩, ⟨cert226,verified226⟩, ⟨cert227,verified227⟩, ⟨cert228,verified228⟩, ⟨cert229,verified229⟩, ⟨cert230,verified230⟩, ⟨cert231,verified231⟩]

private def group29 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert232,verified232⟩, ⟨cert233,verified233⟩, ⟨cert234,verified234⟩, ⟨cert235,verified235⟩, ⟨cert236,verified236⟩, ⟨cert237,verified237⟩, ⟨cert238,verified238⟩, ⟨cert239,verified239⟩]

private def group30 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert240,verified240⟩, ⟨cert241,verified241⟩, ⟨cert242,verified242⟩, ⟨cert243,verified243⟩, ⟨cert244,verified244⟩, ⟨cert245,verified245⟩, ⟨cert246,verified246⟩, ⟨cert247,verified247⟩]

private def group31 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert248,verified248⟩, ⟨cert249,verified249⟩, ⟨cert250,verified250⟩, ⟨cert251,verified251⟩, ⟨cert252,verified252⟩, ⟨cert253,verified253⟩, ⟨cert254,verified254⟩, ⟨cert255,verified255⟩]

private def group32 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert256,verified256⟩, ⟨cert257,verified257⟩, ⟨cert258,verified258⟩, ⟨cert259,verified259⟩, ⟨cert260,verified260⟩, ⟨cert261,verified261⟩, ⟨cert262,verified262⟩, ⟨cert263,verified263⟩]

private def group33 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert264,verified264⟩, ⟨cert265,verified265⟩, ⟨cert266,verified266⟩, ⟨cert267,verified267⟩, ⟨cert268,verified268⟩, ⟨cert269,verified269⟩, ⟨cert270,verified270⟩, ⟨cert271,verified271⟩]

private def group34 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert272,verified272⟩, ⟨cert273,verified273⟩, ⟨cert274,verified274⟩, ⟨cert275,verified275⟩, ⟨cert276,verified276⟩, ⟨cert277,verified277⟩, ⟨cert278,verified278⟩, ⟨cert279,verified279⟩]

private def group35 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert280,verified280⟩, ⟨cert281,verified281⟩, ⟨cert282,verified282⟩, ⟨cert283,verified283⟩, ⟨cert284,verified284⟩, ⟨cert285,verified285⟩, ⟨cert286,verified286⟩, ⟨cert287,verified287⟩]

private def group36 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert288,verified288⟩, ⟨cert289,verified289⟩, ⟨cert290,verified290⟩, ⟨cert291,verified291⟩, ⟨cert292,verified292⟩, ⟨cert293,verified293⟩, ⟨cert294,verified294⟩, ⟨cert295,verified295⟩]

private def group37 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert296,verified296⟩, ⟨cert297,verified297⟩, ⟨cert298,verified298⟩, ⟨cert299,verified299⟩, ⟨cert300,verified300⟩, ⟨cert301,verified301⟩, ⟨cert302,verified302⟩, ⟨cert303,verified303⟩]

private def group38 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert304,verified304⟩, ⟨cert305,verified305⟩, ⟨cert306,verified306⟩, ⟨cert307,verified307⟩, ⟨cert308,verified308⟩, ⟨cert309,verified309⟩, ⟨cert310,verified310⟩, ⟨cert311,verified311⟩]

private def group39 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert312,verified312⟩, ⟨cert313,verified313⟩, ⟨cert314,verified314⟩, ⟨cert315,verified315⟩, ⟨cert316,verified316⟩, ⟨cert317,verified317⟩, ⟨cert318,verified318⟩, ⟨cert319,verified319⟩]

private def group40 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert320,verified320⟩, ⟨cert321,verified321⟩, ⟨cert322,verified322⟩, ⟨cert323,verified323⟩, ⟨cert324,verified324⟩, ⟨cert325,verified325⟩, ⟨cert326,verified326⟩, ⟨cert327,verified327⟩]

private def group41 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert328,verified328⟩, ⟨cert329,verified329⟩, ⟨cert330,verified330⟩, ⟨cert331,verified331⟩, ⟨cert332,verified332⟩, ⟨cert333,verified333⟩, ⟨cert334,verified334⟩, ⟨cert335,verified335⟩]

private def group42 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert336,verified336⟩, ⟨cert337,verified337⟩, ⟨cert338,verified338⟩, ⟨cert339,verified339⟩, ⟨cert340,verified340⟩, ⟨cert341,verified341⟩, ⟨cert342,verified342⟩, ⟨cert343,verified343⟩]

private def group43 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert344,verified344⟩, ⟨cert345,verified345⟩, ⟨cert346,verified346⟩, ⟨cert347,verified347⟩, ⟨cert348,verified348⟩, ⟨cert349,verified349⟩, ⟨cert350,verified350⟩, ⟨cert351,verified351⟩]

private def group44 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert352,verified352⟩, ⟨cert353,verified353⟩, ⟨cert354,verified354⟩, ⟨cert355,verified355⟩, ⟨cert356,verified356⟩, ⟨cert357,verified357⟩, ⟨cert358,verified358⟩, ⟨cert359,verified359⟩]

private def group45 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert360,verified360⟩, ⟨cert361,verified361⟩, ⟨cert362,verified362⟩, ⟨cert363,verified363⟩, ⟨cert364,verified364⟩, ⟨cert365,verified365⟩, ⟨cert366,verified366⟩, ⟨cert367,verified367⟩]

private def group46 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert368,verified368⟩, ⟨cert369,verified369⟩, ⟨cert370,verified370⟩, ⟨cert371,verified371⟩, ⟨cert372,verified372⟩, ⟨cert373,verified373⟩, ⟨cert374,verified374⟩, ⟨cert375,verified375⟩]

private def group47 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert376,verified376⟩, ⟨cert377,verified377⟩, ⟨cert378,verified378⟩, ⟨cert379,verified379⟩, ⟨cert380,verified380⟩, ⟨cert381,verified381⟩, ⟨cert382,verified382⟩, ⟨cert383,verified383⟩]

private def group48 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert384,verified384⟩, ⟨cert385,verified385⟩, ⟨cert386,verified386⟩, ⟨cert387,verified387⟩, ⟨cert388,verified388⟩, ⟨cert389,verified389⟩, ⟨cert390,verified390⟩, ⟨cert391,verified391⟩]

private def group49 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert392,verified392⟩, ⟨cert393,verified393⟩, ⟨cert394,verified394⟩, ⟨cert395,verified395⟩, ⟨cert396,verified396⟩, ⟨cert397,verified397⟩, ⟨cert398,verified398⟩, ⟨cert399,verified399⟩]

private def group50 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert400,verified400⟩, ⟨cert401,verified401⟩, ⟨cert402,verified402⟩, ⟨cert403,verified403⟩, ⟨cert404,verified404⟩, ⟨cert405,verified405⟩, ⟨cert406,verified406⟩, ⟨cert407,verified407⟩]

private def group51 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert408,verified408⟩, ⟨cert409,verified409⟩, ⟨cert410,verified410⟩, ⟨cert411,verified411⟩, ⟨cert412,verified412⟩, ⟨cert413,verified413⟩, ⟨cert414,verified414⟩, ⟨cert415,verified415⟩]

private def group52 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert416,verified416⟩, ⟨cert417,verified417⟩, ⟨cert418,verified418⟩, ⟨cert419,verified419⟩, ⟨cert420,verified420⟩, ⟨cert421,verified421⟩, ⟨cert422,verified422⟩, ⟨cert423,verified423⟩]

private def group53 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert424,verified424⟩, ⟨cert425,verified425⟩, ⟨cert426,verified426⟩, ⟨cert427,verified427⟩, ⟨cert428,verified428⟩, ⟨cert429,verified429⟩, ⟨cert430,verified430⟩, ⟨cert431,verified431⟩]

private def group54 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert432,verified432⟩, ⟨cert433,verified433⟩, ⟨cert434,verified434⟩, ⟨cert435,verified435⟩, ⟨cert436,verified436⟩, ⟨cert437,verified437⟩, ⟨cert438,verified438⟩, ⟨cert439,verified439⟩]

private def group55 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert440,verified440⟩, ⟨cert441,verified441⟩, ⟨cert442,verified442⟩, ⟨cert443,verified443⟩, ⟨cert444,verified444⟩, ⟨cert445,verified445⟩, ⟨cert446,verified446⟩, ⟨cert447,verified447⟩]

private def group56 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert448,verified448⟩, ⟨cert449,verified449⟩, ⟨cert450,verified450⟩, ⟨cert451,verified451⟩, ⟨cert452,verified452⟩, ⟨cert453,verified453⟩, ⟨cert454,verified454⟩, ⟨cert455,verified455⟩]

private def group57 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert456,verified456⟩, ⟨cert457,verified457⟩, ⟨cert458,verified458⟩, ⟨cert459,verified459⟩, ⟨cert460,verified460⟩, ⟨cert461,verified461⟩, ⟨cert462,verified462⟩, ⟨cert463,verified463⟩]

private def group58 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert464,verified464⟩, ⟨cert465,verified465⟩, ⟨cert466,verified466⟩, ⟨cert467,verified467⟩, ⟨cert468,verified468⟩, ⟨cert469,verified469⟩, ⟨cert470,verified470⟩, ⟨cert471,verified471⟩]

private def group59 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert472,verified472⟩, ⟨cert473,verified473⟩, ⟨cert474,verified474⟩, ⟨cert475,verified475⟩, ⟨cert476,verified476⟩, ⟨cert477,verified477⟩, ⟨cert478,verified478⟩, ⟨cert479,verified479⟩]

private def group60 : Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![⟨cert480,verified480⟩, ⟨cert481,verified481⟩, ⟨cert482,verified482⟩, ⟨cert483,verified483⟩, ⟨cert484,verified484⟩, ⟨cert485,verified485⟩, ⟨cert486,verified486⟩, ⟨cert487,verified487⟩]

private def groups : Fin 61 → Fin 8 → {c : Cert // Arithmetic c ∧ Layout c} :=
  ![group00, group01, group02, group03, group04, group05, group06, group07, group08, group09, group10, group11, group12, group13, group14, group15, group16, group17, group18, group19, group20, group21, group22, group23, group24, group25, group26, group27, group28, group29, group30, group31, group32, group33, group34, group35, group36, group37, group38, group39, group40, group41, group42, group43, group44, group45, group46, group47, group48, group49, group50, group51, group52, group53, group54, group55, group56, group57, group58, group59, group60]

private def certificate (k : Fin 488) : {c : Cert // Arithmetic c ∧ Layout c} :=
  groups ⟨k.val/8, by have := k.isLt; omega⟩ ⟨k.val%8, Nat.mod_lt _ (by decide)⟩

private theorem separated : ∀ k : Fin 487,
    pos (certificate k.castSucc).val false 1 + 10^108 <
    pos (certificate k.succ).val false 1 := by decide +kernel

private theorem choice_exists (k : Fin 488) :
    ∃ a : Point, |a.x 1 - (pos (certificate k).val false 1:ℝ)/(D:ℝ)| ≤ 1/10^40 :=
  exists_point (certificate k).property.1 (certificate k).property.2

private def points (k : Fin 488) : Point := Classical.choose (choice_exists k)

private theorem different_points : StrictMono (fun k => (points k).x 1) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro k
  exact spaced (separated k) (Classical.choose_spec (choice_exists k.castSucc))
    (Classical.choose_spec (choice_exists k.succ))

/-- The 488 ordered real witnesses and their labelings occupy 9,838,080
nonphysical chart points, all with real coordinates. -/
theorem axial_exclusions :
    Nonempty (Fin 9838080 ↪ {s : NonphysicalRoot // ∀ i, (s.val.val i).im=0}) := by
  let e := labelled_injection points different_points.injective
  let realMap : (Fin 488 × Frame) ↪ {s : NonphysicalRoot // ∀ i, (s.val.val i).im=0} :=
    ⟨fun v => ⟨e v, by
      intro i
      change ((placed (points v.1) v.2).val.val i).im=0
      rw [placed_val]
      rfl⟩, fun _ _ h => e.injective (congrArg Subtype.val h)⟩
  have card : Fintype.card (Fin 488 × Frame) = 9838080 := by
    rw [Fintype.card_prod,Fintype.card_fin,card_frame]
  exact ⟨(Fintype.equivFinOfCardEq card).symm.toEmbedding.trans realMap⟩

end EightVortex.Axial
